import Langlands.Representation.RealReductive.Tempered

/-!
# Normalized inverse coefficients on `⁰G`

The normalization for a unit `K`-finite vector is given by the diagonal case of
Schur orthogonality for a discrete series, in inverse-coefficient form.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)

/-- The diagonal inverse coefficient, scaled by the formal degree `d`. -/
def normalizedInverseCoefficient (x : π.Space) (d : ℝ) (g : R.zeroGroup) : ℂ :=
  (d : ℂ) * ⟪x, π.action (g : G)⁻¹ x⟫_ℂ

/-- The vector is unit and `K`-finite, and `d` is positive and satisfies the
formal-degree identity for its inverse coefficients with respect to `μ`. -/
def IsNormalizedInverseCoefficient [MeasurableSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (x : π.Space) (d : ℝ) : Prop :=
  x ∈ Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact ∧
  ‖x‖ = 1 ∧ 0 < d ∧
  let a := fun (y : π.Space) (g : R.zeroGroup) => ⟪x, π.action (g : G)⁻¹ y⟫_ℂ
  ∀ y z : π.Space,
    Integrable (fun g => ⟪a y g, a z g⟫_ℂ) μ ∧
    (d : ℂ) * (∫ g, ⟪a y g, a z g⟫_ℂ ∂μ) = ⟪y, z⟫_ℂ

end Langlands.RealReductive.RealReductiveGroup
