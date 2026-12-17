import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # The spectral weight and the projected polytope -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory GMFamily

universe u v

/-- Euclidean volume of the hull after projection to `V`. -/
def projectedWeight {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {I : Type v} [Finite I] (Y : I → E) : ℝ := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact arthurWeight volume (fun i => V.orthogonalProjectionOnto (Y i))

/-- For a positive orthogonal set of negative heights the regular limit of
the chamber sum is the volume in the entire relative space. -/
def WeightHullStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H : Finset E → a), IsPositiveOrthogonalSet R a (-H) →
      twistedWeight R a H =
        (projectedWeight (relativeSpace R a)
          (fun P : parabolics R a => (↑(-H P.val) : E)) : ℂ)

end Langlands.Endoscopy.Weighted
