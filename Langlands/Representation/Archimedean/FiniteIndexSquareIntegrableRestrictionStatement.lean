import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! # Square-integrability under restriction to an open subgroup of finite index -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An irreducible continuous unitary action whose Hilbert-space coefficients are
square integrable has a closed irreducible square-integrable constituent upon
restriction to an open subgroup of finite index. -/
def FiniteIndexSquareIntegrableRestrictionStatement
    [IsTopologicalGroup G] [BorelSpace G] [CompleteSpace E] : Prop :=
  ∀ (H : Subgroup G) [Finite (G ⧸ H)] [MeasurableSpace H] [BorelSpace H],
    IsOpen (H : Set G) → ∀ (μ : Measure G), μ.IsHaarMeasure →
    ∀ (π : G →* (E →L[ℂ] E)), IsContinuousRepresentation π →
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible π →
    (∀ x y, MemLp (fun g => ⟪x, π g y⟫_ℂ) 2 μ) →
    let ν := μ.comap (Subtype.val : H → G)
    ν.IsHaarMeasure ∧
      ∃ (M : Submodule ℂ E) (_ : IsClosed (M : Set E))
        (hM : ∀ (h : H) (x : M), π (h : G) x ∈ M),
        let σ := invariantSubmoduleRepresentation (π.comp H.subtype) M hM
        IsContinuousRepresentation σ ∧ IsTopologicallyIrreducible σ ∧
          (∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
          ∀ x y, MemLp (fun h => ⟪x, σ h y⟫_ℂ) 2 ν

end Langlands.Archimedean
