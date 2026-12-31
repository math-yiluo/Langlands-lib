import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist
import Langlands.Stabilization.Local.WeightedPadic.TemperedInductionReductionProof
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof

/-! # Tempered realization of the generating series -/

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Realize the trace of each series on its prescribed compact picture. -/
theorem temperedInduction : TemperedInduction.{u} := by
  intro F _ _ _ _ _ X hX C S ν
  obtain ⟨R, hR, hP⟩ := S.induces
  let σ := WeightedPadic.TemperedInduction.induced
    Aubert.General.RepresentedParabolic.normalizedExponentAnalyticTempered hX C.full hR hP ν
    (S.τ.imaginaryTwist C.d ν) (LinearEquiv.refl ℂ S.τ.π)
    (fun m v => (TemperedOmega.imaginaryTwist_apply C.d S.τ ν m v).symm)
  exact ⟨σ, rfl, ⟨Representation.Equiv.refl _⟩⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation
