import Langlands.Group.GL.PowerChamber
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Norm bands for integral block weights -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
universe u

variable {K : Type u} [NormedField K] {n : ℕ}

/-- At weight `m` the norm lies strictly between the adjacent half steps
about `2 * m`. The two outermost bands extend to the ends of the norm range. -/
def NormBand (π : Kˣ) (M m : ℤ) (t : Kˣ) : Prop :=
  -M ≤ m ∧ m ≤ M ∧
  (-M < m → ‖(t : K)‖ < ‖(π : K)‖ ^ (2 * m - 1)) ∧
  (m < M → ‖(π : K)‖ ^ (2 * m + 1) < ‖(t : K)‖)

/-- Two separating scales for every ordered pair, one adjacent to each
of the two weights. -/
def WeightChamber (B : BlockShape n) (π : Kˣ) (w : Fin B.length → ℤ)
    (x : GeneralLinear n K) : Prop :=
  B.PowerChamber (fun i _ => π ^ (1 - 2 * w i)) x ∧
  B.PowerChamber (fun _ j => π ^ (-1 - 2 * w j)) x

/-- Disjointness and inversion of the bands, geometric chamber properties,
and the assignment of diagonal entries to bands by an intertwiner. -/
def WeightChamberStatement : Prop :=
  ∀ {K : Type u} [NormedField K] (π : Kˣ), ‖(π : K)‖ < 1 → ∀ M : ℤ, 0 ≤ M →
    (∀ t : Kˣ, ‖(t : K)‖ = 1 → NormBand π M 0 t) ∧
    (∀ (t : Kˣ) m, NormBand π M m t⁻¹ ↔ NormBand π M (-m) t) ∧
    (∀ t i j, NormBand π M i t → NormBand π M j t → i = j) ∧
    ∀ {n : ℕ} (B : BlockShape n) (w : Fin B.length → ℤ), StrictAnti w →
      (∀ i, -M ≤ w i ∧ w i ≤ M) →
      (∀ i, -M < w i → ∃ j, i < j) → (∀ i, w i < M → ∃ j, j < i) →
      (∀ x, B.WeightChamber π w x →
        (∀ g ∈ B.leviSubgroup K, B.WeightChamber π w (g⁻¹ * x * g)) ∧
        (∀ y, B.WeightChamber π w y → ∀ g, x * g = g * y → g ∈ B.leviSubgroup K) ∧
        ∀ v ∈ B.unipotentSubgroup K,
          Tendsto (fun k : ℕ => x ^ k * v * (x ^ k)⁻¹) atTop (𝓝 1)) ∧
      ∀ (d : Fin n → Kˣ) (D : GeneralLinear n K),
        D.val = Matrix.diagonal (fun p => (d p : K)) →
        (B.WeightChamber π w D ↔ ∀ p, NormBand π M (w (B.coordinateBlock p)) (d p)) ∧
        ∀ x, B.WeightChamber π w x → ∀ g : GeneralLinear n K, x * g = g * D →
          (∀ p q, g p q ≠ 0 → NormBand π M (w (B.coordinateBlock p)) (d q)) ∧
          ∃ σ : Equiv.Perm (Fin n), ∀ p, NormBand π M (w (B.coordinateBlock p)) (d (σ p))

end Langlands.GeneralLinear.BlockShape
