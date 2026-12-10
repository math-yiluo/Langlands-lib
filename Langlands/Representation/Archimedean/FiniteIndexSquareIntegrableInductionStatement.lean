import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Comap

/-! # Square-integrability under induction from a normal subgroup of finite index -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Square-integrable coefficients on an open normal subgroup of finite index
give an irreducible unitary representation with square-integrable coefficients
on the ambient group. -/
def FiniteIndexSquareIntegrableInductionStatement
    [IsTopologicalGroup G] [BorelSpace G] [CompleteSpace E] : Prop :=
  ∀ (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] [MeasurableSpace H] [BorelSpace H],
    IsOpen (H : Set G) → ∀ (μ : Measure G), μ.IsHaarMeasure → μ.IsMulRightInvariant →
    ∀ (π : H →* (E →L[ℂ] E)), IsContinuousRepresentation π →
    (∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible π →
    (∀ x y, MemLp (fun h => ⟪x, π h y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G))) →
    let P := PiLp 2 (fun _ : Fin (Fintype.card (G ⧸ H)) => E)
    ∃ (M : Submodule ℂ P) (_ : IsClosed (M : Set P)) (σ : G →* (M →L[ℂ] M)),
      IsContinuousRepresentation σ ∧ IsTopologicallyIrreducible σ ∧
        (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
        ∀ x y, MemLp (fun g => ⟪x, σ g y⟫_ℂ) 2 μ

end Langlands.Archimedean
