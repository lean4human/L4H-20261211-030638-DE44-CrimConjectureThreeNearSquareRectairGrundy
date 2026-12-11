import Mathlib

-- Evaluator and rectair construction adapted from TrureTuring, Apache-2.0.
-- D5/S0/Certificates/Games/CrimGrundyRefutation.lean at 1161e97e2525bf5f234321685d4420c8c52f30a4.

/-- Row lengths; paper positions have positive entries in decreasing order. -/
private abbrev crimNearSquarePosition := List ℕ

/-- Remove any positive row, preserving the order of all remaining rows. -/
private def crimNearSquareRowMoves (p : crimNearSquarePosition) : List crimNearSquarePosition :=
  List.rec [] (fun n tail rest => (if n = 0 then [] else [tail]) ++ rest.map (n :: ·)) p

/-- Number of cells in column j, with columns numbered from zero. -/
private def crimNearSquareHeight (p : crimNearSquarePosition) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun n _ rest j => (if j < n then 1 else 0) + rest j) p

/-- Conjugation lists the positive column heights in increasing column order. -/
private def crimNearSquareConjugate (p : crimNearSquarePosition) : crimNearSquarePosition :=
  ((List.range p.sum).map (crimNearSquareHeight p)).filter (· != 0)

/-- All CRIM moves: row deletion, or conjugate-row-conjugate column deletion. -/
private def crimNearSquareMoves (p : crimNearSquarePosition) : List crimNearSquarePosition :=
  crimNearSquareRowMoves p ++ (crimNearSquareRowMoves (crimNearSquareConjugate p)).map crimNearSquareConjugate

private def crimNearSquareRowDecreases (p q : crimNearSquarePosition) (h : q ∈ crimNearSquareRowMoves p) : q.sum < p.sum := by
  induction p generalizing q with
  | nil => simp [crimNearSquareRowMoves] at h
  | cons n p ih =>
    simp only [crimNearSquareRowMoves, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨s, hs, rfl⟩
    · split_ifs at h with hn
      · simp at h
      · simp only [List.mem_singleton] at h
        subst q
        simp only [List.sum_cons]
        omega
    · simpa using Nat.add_lt_add_left (ih s hs) n

private def crimNearSquareSumIndicator (w n : ℕ) (h : n ≤ w) :
    ((List.range w).map (fun j => if j < n then 1 else 0)).sum = n := by
  induction w with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases hn : n ≤ w
    · rw [ih hn, if_neg (by omega)]
      omega
    · have : n = w + 1 := by omega
      subst n
      have he : ((List.range w).map (fun j => if j < w + 1 then 1 else 0)) =
          (List.range w).map (fun _ => 1) := by
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp [show j < w + 1 by omega]
      rw [he]
      simp

private def crimNearSquareSumHeights (p : crimNearSquarePosition) (w : ℕ) (h : ∀ n ∈ p, n ≤ w) :
    ((List.range w).map (crimNearSquareHeight p)).sum = p.sum := by
  induction p with
  | nil => simp [crimNearSquareHeight]
  | cons n p ih =>
    change ((List.range w).map (fun j => (if j < n then 1 else 0) + crimNearSquareHeight p j)).sum =
      n + p.sum
    rw [List.sum_map_add, crimNearSquareSumIndicator w n (h n (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

private def crimNearSquareSumNonzero (p : crimNearSquarePosition) : (p.filter (· != 0)).sum = p.sum := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    by_cases hn : n = 0 <;> simp [hn, ih]

private def crimNearSquareConjugateSum (p : crimNearSquarePosition) : (crimNearSquareConjugate p).sum = p.sum := by
  rw [crimNearSquareConjugate, crimNearSquareSumNonzero]
  exact crimNearSquareSumHeights p p.sum (fun n hn => List.single_le_sum (fun x _ => Nat.zero_le x) n hn)

private def crimNearSquareMoveDecreases (p q : crimNearSquarePosition) (h : q ∈ crimNearSquareMoves p) : q.sum < p.sum := by
  simp only [crimNearSquareMoves, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨s, hs, rfl⟩
  · exact crimNearSquareRowDecreases p q h
  · simpa [crimNearSquareConjugateSum] using crimNearSquareRowDecreases (crimNearSquareConjugate p) s hs

private def crimNearSquareMissingNonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

/-- Least natural number absent from a finite set, using Mathlib finite minima. -/
private def crimNearSquareMex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (crimNearSquareMissingNonempty s)

/-- Sprague–Grundy evaluation by well-founded recursion on the total cell count. -/
private def crimNearSquareGrundy : crimNearSquarePosition → ℕ :=
  (measure List.sum).wf.fix fun p rec =>
    crimNearSquareMex ((crimNearSquareMoves p).attach.map (fun q => rec q.val (crimNearSquareMoveDecreases p q.val q.property))).toFinset

/-- The rectair [c^(r-k), c-1, ..., c-k]; the claim supplies its valid range. -/
private def crimNearSquareRectair (r c k : ℕ) : crimNearSquarePosition :=
  List.replicate (r - k) c ++ (List.range k).map (fun i => c - (i + 1))

/-- The displayed formula, the four small cases and the literal final sentence. -/
def wishpool_target_prop : Prop :=
  (∀ r k : ℕ, 7 ≤ r → k < min r (r - 1) →
    crimNearSquareGrundy (crimNearSquareRectair r (r - 1) k) =
      if k = r - 2 ∧ r % 2 = 1 then 3 else 1) ∧
  crimNearSquareGrundy (crimNearSquareRectair 3 2 1) = 3 ∧
  crimNearSquareGrundy (crimNearSquareRectair 5 4 3) = 3 ∧
  crimNearSquareGrundy (crimNearSquareRectair 4 3 2) = 2 ∧
  crimNearSquareGrundy (crimNearSquareRectair 6 5 4) = 5 ∧
  crimNearSquareGrundy [] = 1 ∧
  (∀ r c k : ℕ, 0 < r → 0 < c → k < min r c →
    ¬ (c = r - 1 ∧
      (7 ≤ r ∨ (r = 3 ∧ k = 1) ∨ (r = 5 ∧ k = 3) ∨
        (r = 4 ∧ k = 2) ∨ (r = 6 ∧ k = 4))) →
    crimNearSquareGrundy (crimNearSquareRectair r c k) = 1)
