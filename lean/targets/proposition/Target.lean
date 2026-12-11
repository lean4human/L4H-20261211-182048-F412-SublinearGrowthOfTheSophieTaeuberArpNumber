import Mathlib

def wishpool_target_prop : Prop :=
  let Cell := ℤ × ℤ × Bool
  let cellRegion (cell : Cell) : Set (ℝ × ℝ) :=
    {p |
      let u := p.1 - (cell.1 : ℝ)
      let v := p.2 - (cell.2.1 : ℝ)
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (if cell.2.2 = true then 1 ≤ u + v else u + v ≤ 1)}
  let hexagon (n : ℕ) : Set (ℝ × ℝ) :=
    {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}
  let pieceRegion (piece : Finset Cell) : Set (ℝ × ℝ) :=
    {p | ∃ cell ∈ piece, p ∈ cellRegion cell}
  let squaredDistance (p q : ℝ × ℝ) : ℝ :=
    let u := p.1 - q.1
    let v := p.2 - q.2
    u ^ 2 + u * v + v ^ 2
  let congruent (A B : Set (ℝ × ℝ)) : Prop :=
    ∃ f : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ p q, squaredDistance (f p) (f q) = squaredDistance p q) ∧
        f '' A = B
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ (r : ℕ) (pieces : Fin r → Finset Cell),
        2 ≤ r ∧
        (∀ i, (pieces i).Nonempty ∧ Convex ℝ (pieceRegion (pieces i))) ∧
        (∀ cell, cellRegion cell ⊆ hexagon n ↔ ∃ i, cell ∈ pieces i) ∧
        (∀ i j, i ≠ j →
          Disjoint (pieces i) (pieces j) ∧
            ¬ congruent (pieceRegion (pieces i)) (pieceRegion (pieces j))) ∧
        (∀ i j, ((pieces i).card : ℝ) - ((pieces j).card : ℝ) < ε * (n : ℝ))
