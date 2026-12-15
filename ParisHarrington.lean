import Std

/-! Infinite Ramsey and the Paris–Harrington principle, using only Lean's Std.
    Finite subsets are represented by their strictly increasing lists. -/
namespace ParisHarrington

abbrev Region := Nat → Prop

def Large (S : Region) : Prop := ∀ b : Nat, ∃ x, S x ∧ b < x

def Block (S : Region) : List Nat → Prop
  | [] => True
  | x :: xs => S x ∧ Block (fun y => S y ∧ x < y) xs

theorem Block.mono {xs : List Nat} {S U : Region} (h : Block S xs)
    (sub : ∀ x, S x → U x) : Block U xs := by
  induction xs generalizing S U with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨sub x h.1, ih h.2 (fun y hy => ⟨sub y hy.1, hy.2⟩)⟩

theorem Block.mem {xs : List Nat} {S : Region} (h : Block S xs)
    {y : Nat} (hy : y ∈ xs) : S y := by
  induction xs generalizing S with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | ht
    · exact h.1
    · exact (ih h.2 ht).1

def Mono {r : Nat} (k : Nat) (S : Region) (f : List Nat → Fin r) (d : Fin r) :=
  ∀ xs, xs.length = k → Block S xs → f xs = d

/-- An unbounded set of natural numbers. -/
structure Pool where
  carrier : Region
  large : Large carrier

def allNat : Pool := ⟨fun _ => True, fun b => ⟨b+1, trivial, by omega⟩⟩

noncomputable def pivot (A : Pool) : Nat := Classical.choose (A.large 0)

theorem pivot_mem (A : Pool) : A.carrier (pivot A) :=
  (Classical.choose_spec (A.large 0)).1

def above (A : Pool) (a : Nat) : Pool where
  carrier y := A.carrier y ∧ a < y
  large b := by
    obtain ⟨y, hy, ht⟩ := A.large (a+b)
    exact ⟨y, ⟨hy, by omega⟩, by omega⟩

/-- Finite pigeonhole principle for unbounded subsets of the naturals. -/
theorem pigeon {r : Nat} (A : Pool) (f : Nat → Fin r) :
    ∃ d, Large (fun x => A.carrier x ∧ f x = d) := by
  apply Classical.byContradiction
  intro neg
  have bounded (n : Nat) : ∃ b, ∀ x, A.carrier x → (f x).val < n → x ≤ b := by
    induction n with
    | zero => exact ⟨0, fun _ _ hn => by omega⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      by_cases hn : n < r
      · have small : ¬ Large (fun x => A.carrier x ∧ f x = ⟨n,hn⟩) :=
          fun h => neg ⟨_, h⟩
        obtain ⟨a, ha⟩ := Classical.not_forall.mp small
        refine ⟨a+b, ?_⟩
        intro x hx ht
        by_cases he : (f x).val = n
        · have : ¬ a < x := fun h => ha ⟨x, ⟨hx, Fin.ext he⟩, h⟩
          omega
        · have := hb x hx (by omega)
          omega
      · exact ⟨b, fun x hx _ => hb x hx (by have := (f x).isLt; omega)⟩
  obtain ⟨b, hb⟩ := bounded r
  obtain ⟨x, hx, ht⟩ := A.large b
  exact Nat.not_lt_of_ge (hb x hx (f x).isLt) ht

def Inside (A B : Pool) := ∀ x, A.carrier x → B.carrier x

/-- Repeatedly thin an infinite set. Later stages lie in all earlier stages. -/
theorem tower (A : Pool) (P : Nat → Pool → Pool → Prop)
    (step : ∀ i X, ∃ Y, Inside Y X ∧ P i X Y) :
    ∃ T : Nat → Pool, T 0 = A ∧ (∀ i, P i (T i) (T (i+1))) ∧
      ∀ i j, i ≤ j → Inside (T j) (T i) := by
  let next := fun i X => Classical.choose (step i X)
  let T : Nat → Pool := Nat.rec A next
  have h (i : Nat) : Inside (T (i+1)) (T i) ∧ P i (T i) (T (i+1)) :=
    Classical.choose_spec (step i (T i))
  refine ⟨T, rfl, fun i => (h i).2, ?_⟩
  intro i j hij
  induction hij with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun x hx => ih x ((h _).1 x hx)

/-- Infinite Ramsey theorem, all finite uniformities and all finite palettes. -/
theorem infinite_ramsey {r : Nat} (k : Nat) (A : Pool) (f : List Nat → Fin r) :
    ∃ B : Pool, Inside B A ∧ ∃ d, Mono k B.carrier f d := by
  induction k generalizing A f with
  | zero =>
    refine ⟨A, fun _ hx => hx, f [], ?_⟩
    intro xs h _
    cases xs with
    | nil => rfl
    | cons => simp at h
  | succ k ih =>
    let P := fun (_ : Nat) (X Y : Pool) =>
      (∀ y, Y.carrier y → pivot X < y) ∧
      ∃ d, Mono k Y.carrier (fun xs => f (pivot X :: xs)) d
    have next (i : Nat) (X : Pool) : ∃ Y, Inside Y X ∧ P i X Y := by
      obtain ⟨Y, hY, hmono⟩ := ih (above X (pivot X)) (fun xs => f (pivot X :: xs))
      exact ⟨Y, fun y hy => (hY y hy).1, fun y hy => (hY y hy).2, hmono⟩
    obtain ⟨T, h0, hstep, hsub⟩ := tower A P next
    let a := fun i => pivot (T i)
    let col := fun i => Classical.choose (hstep i).2
    have inc {i j : Nat} (h : i < j) : a i < a j :=
      (hstep i).1 _ (hsub (i+1) j h _ (pivot_mem (T j)))
    have ge (i : Nat) : i ≤ a i := by
      induction i with
      | zero => omega
      | succ i hi => exact Nat.lt_of_le_of_lt hi (inc (Nat.lt_succ_self i))
    obtain ⟨d, hd⟩ := pigeon allNat col
    let S : Region := fun x => ∃ i, col i = d ∧ a i = x
    have hs : Large S := by
      intro b
      obtain ⟨i, ⟨_, hi⟩, hbi⟩ := hd b
      exact ⟨a i, ⟨i, hi, rfl⟩, Nat.lt_of_lt_of_le hbi (ge i)⟩
    refine ⟨⟨S, hs⟩, ?_, d, ?_⟩
    · rintro x ⟨i, _, rfl⟩
      rw [← h0]
      exact hsub 0 i (Nat.zero_le _) _ (pivot_mem (T i))
    · intro xs hlen hxs
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨i, hi, rfl⟩ := hxs.1
        rw [← hi]
        apply Classical.choose_spec (hstep i).2 xs (Nat.succ.inj hlen)
        apply hxs.2.mono
        rintro y ⟨⟨j, _, rfl⟩, hlt⟩
        change a i < a j at hlt
        have hij : i < j := by
          by_cases h : j < i
          · have := inc h; omega
          · by_cases he : i = j
            · subst j; omega
            · omega
        exact hsub (i+1) j hij _ (pivot_mem (T j))

/-- A strict upper bound on each entry of a list. -/
def limit : List Nat → Nat
  | [] => 0
  | x :: xs => max (x+1) (limit xs)

theorem mem_limit {xs : List Nat} {y : Nat} (h : y ∈ xs) : y < limit xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [limit]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

theorem limit_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x < b) : limit xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [limit]
    omega

def Stable {r : Nat} (F : Nat → List Nat → Fin r) (B : Pool) (xs : List Nat) :=
  ∀ i j, B.carrier i → B.carrier j → F i xs = F j xs

/-- Stabilize finitely many coordinates of a sequence of colorings, by
    induction on tuple length and then on the number of possible heads. -/
theorem stabilize {r : Nat} (k b : Nat) (A : Pool) (F : Nat → List Nat → Fin r) :
    ∃ B : Pool, Inside B A ∧ ∀ xs, xs.length = k → limit xs ≤ b → Stable F B xs := by
  induction k generalizing A F with
  | zero =>
    obtain ⟨d, hd⟩ := pigeon A (fun n => F n [])
    refine ⟨⟨_, hd⟩, fun _ hx => hx.1, ?_⟩
    intro xs h _
    cases xs with
    | nil => exact fun _ _ hi hj => hi.2.trans hj.2.symm
    | cons => simp at h
  | succ k ih =>
    have heads (n : Nat) : ∃ B : Pool, Inside B A ∧
        ∀ x, x < n → ∀ xs, xs.length = k → limit xs ≤ b → Stable F B (x :: xs) := by
      induction n with
      | zero => exact ⟨A, fun _ hx => hx, fun x h => by omega⟩
      | succ n hn =>
        obtain ⟨B, hBA, hb⟩ := hn
        obtain ⟨C, hCB, hc⟩ := ih B (fun i xs => F i (n :: xs))
        refine ⟨C, fun y hy => hBA y (hCB y hy), ?_⟩
        intro x hx xs hl hm
        by_cases he : x = n
        · subst x; exact hc xs hl hm
        · exact fun i j hi hj => hb x (by omega) xs hl hm i j (hCB i hi) (hCB j hj)
    obtain ⟨B, hBA, hb⟩ := heads b
    refine ⟨B, hBA, ?_⟩
    intro xs hl hm
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [limit] at hm
      exact hb x (by omega) xs (Nat.succ.inj hl) (by omega)

/-- Diagonal compactness. For any finite interval, arbitrarily late members
    of F agree with a single global coloring on all k-tuples in the interval. -/
theorem compactness {r : Nat} (k : Nat) (F : Nat → List Nat → Fin r) :
    ∃ f : List Nat → Fin r, ∀ b, ∃ n, b < n ∧
      ∀ xs, xs.length = k → limit xs ≤ b → F n xs = f xs := by
  let P := fun (i : Nat) (_ Y : Pool) =>
    ∀ xs, xs.length = k → limit xs ≤ i → Stable F Y xs
  obtain ⟨T, _, hstep, hsub⟩ := tower allNat P (fun i X => stabilize k i X F)
  refine ⟨fun xs => F (pivot (T (limit xs + 1))) xs, ?_⟩
  intro b
  obtain ⟨n, hn, hbn⟩ := (T (b+1)).large b
  refine ⟨n, hbn, ?_⟩
  intro xs hl hm
  exact hstep (limit xs) xs hl (Nat.le_refl _) n _
    (hsub (limit xs + 1) (b+1) (by omega) n hn) (pivot_mem _)

/-- Check the list encoding against the standard predicate for strict order. -/
theorem block_iff {S : Region} {xs : List Nat} :
    Block S xs ↔ xs.Pairwise (· < ·) ∧ ∀ y ∈ xs, S y := by
  induction xs generalizing S with
  | nil => simp [Block]
  | cons x xs ih =>
    rw [Block, ih, List.pairwise_cons]
    constructor
    · rintro ⟨hx, hp, hm⟩
      refine ⟨⟨fun y hy => (hm y hy).2, hp⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact hx
      · exact (hm y ht).1
    · rintro ⟨⟨hlt, hp⟩, hm⟩
      exact ⟨hm x (by simp), hp, fun y hy => ⟨hm y (List.mem_cons_of_mem x hy), hlt y hy⟩⟩

theorem take_block (A : Pool) (n : Nat) :
    ∃ xs : List Nat, xs.length = n ∧ Block A.carrier xs := by
  induction n generalizing A with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    obtain ⟨xs, hl, hs⟩ := ih (above A (pivot A))
    exact ⟨pivot A :: xs, by simp [hl], pivot_mem A, hs⟩

def interval (a N : Nat) : Region := fun x => a ≤ x ∧ x ≤ N

/-- The witness is x :: xs, so x is its least element. -/
def Good (a N k m : Nat) (g : Nat → Nat) (x : Nat) (xs : List Nat) : Prop :=
  Block (interval a N) (x :: xs) ∧
  k ≤ (x :: xs).length ∧ m ≤ (x :: xs).length ∧ g x < (x :: xs).length

def Wins {r : Nat} (a N k m : Nat) (g : Nat → Nat) (f : List Nat → Fin r) : Prop :=
  ∃ x xs d, Good a N k m g x xs ∧ Mono k (fun y => y ∈ x :: xs) f d

/-- Use a global coloring whose finite restrictions occur among hypothetical
    counterexamples. The minimum is fixed before the size is chosen. -/
theorem uniform_bound (a k m r : Nat) (g : Nat → Nat) :
    ∃ N, a ≤ N ∧ ∀ f : List Nat → Fin r, Wins a N k m g f := by
  apply Classical.byContradiction
  intro neg
  have bad (i : Nat) : ∃ f : List Nat → Fin r, ¬ Wins a (a+i) k m g f := by
    apply Classical.not_forall.mp
    exact fun h => neg ⟨a+i, by omega, h⟩
  let F := fun i => Classical.choose (bad i)
  obtain ⟨f, hf⟩ := compactness k F
  obtain ⟨B, hB, d, hd⟩ := infinite_ramsey k (above allNat a) f
  let x := pivot B
  have hx : B.carrier x := pivot_mem B
  obtain ⟨xs, hl, hs⟩ := take_block (above B x) (k + m + g x)
  have H : Block B.carrier (x :: xs) := ⟨hx, hs⟩
  obtain ⟨n, hn, heq⟩ := hf (limit (x :: xs))
  apply Classical.choose_spec (bad n)
  refine ⟨x, xs, d, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine block_iff.mpr ⟨(block_iff.mp H).1, ?_⟩
    intro y hy
    have := (hB y (H.mem hy)).2
    have := mem_limit hy
    change a ≤ y ∧ y ≤ a+n
    omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · intro ys hlen hy
    have hle : limit ys ≤ limit (x :: xs) := limit_le (fun _ h => mem_limit (hy.mem h))
    exact (heq ys hlen hle).trans (hd ys hlen (hy.mono (fun _ h => H.mem h)))

/-- The actual finite domain of a coloring: k-element subsets of [a,N]. -/
abbrev Edge (a N k : Nat) := {ys : List Nat //
  ys.length = k ∧ ys.Pairwise (· < ·) ∧ ∀ y ∈ ys, a ≤ y ∧ y ≤ N}

def Homogeneous {a N k r : Nat} (f : Edge a N k → Fin r) (H : List Nat) (d : Fin r) :=
  ∀ e : Edge a N k, (∀ y ∈ e.val, y ∈ H) → f e = d

/-- Arbitrary growth threshold on the least element, with no monotonicity
    or computability assumption on g. No extension of f is required of the user. -/
theorem generalized (a k m r : Nat) (hr : 0 < r) (g : Nat → Nat) :
    ∃ N, a ≤ N ∧ ∀ f : Edge a N k → Fin r, ∃ x xs d,
      (x :: xs).Pairwise (· < ·) ∧
      (∀ y ∈ x :: xs, a ≤ y ∧ y ≤ N) ∧
      k ≤ (x :: xs).length ∧ m ≤ (x :: xs).length ∧
      g x < (x :: xs).length ∧ Homogeneous f (x :: xs) d := by
  letI := Classical.propDecidable
  obtain ⟨N, ha, hN⟩ := uniform_bound a k m r g
  refine ⟨N, ha, ?_⟩
  intro f
  let ext : List Nat → Fin r := fun ys =>
    if h : ys.length = k ∧ ys.Pairwise (· < ·) ∧ ∀ y ∈ ys, a ≤ y ∧ y ≤ N
    then f ⟨ys, h⟩ else ⟨0, hr⟩
  obtain ⟨x, xs, d, ⟨hH, hk, hm, hg⟩, hd⟩ := hN ext
  obtain ⟨hp, hi⟩ := block_iff.mp hH
  refine ⟨x, xs, d, hp, hi, hk, hm, hg, ?_⟩
  rintro ⟨ys, he⟩ hsub
  have heq := hd ys he.1 (block_iff.mpr ⟨he.2.1, hsub⟩)
  dsimp only [ext] at heq
  rw [dif_pos he] at heq
  exact heq

/-- Strict Paris–Harrington principle on the positive initial interval [1,N]. -/
theorem paris_harrington (k m r : Nat) (hr : 0 < r) :
    ∃ N, 1 ≤ N ∧ ∀ f : Edge 1 N k → Fin r, ∃ x xs d,
      (x :: xs).Pairwise (· < ·) ∧
      (∀ y ∈ x :: xs, 1 ≤ y ∧ y ≤ N) ∧
      k ≤ (x :: xs).length ∧ m ≤ (x :: xs).length ∧
      x < (x :: xs).length ∧ Homogeneous f (x :: xs) d :=
  generalized 1 k m r hr (fun x => x)

#print axioms block_iff
#print axioms infinite_ramsey
#print axioms compactness
#print axioms uniform_bound
#print axioms generalized
#print axioms paris_harrington


end ParisHarrington
