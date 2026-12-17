import Langlands.TraceFormula.L2Factorization.MultiplicitySpace
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

/-! # A twisted test on a fixed isotypic component -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Endoscopy.TwistedDiscrete

universe u v

/-- On an isotypic component of finite multiplicity, split the trace of an integrated
operator followed on its right by a twist. The twist on the irreducible model has the
same covariance as the ambient twist. Its inverse enters the multiplicity action.
The test on the model has finite-dimensional image, possibly in an infinite-dimensional
representation. Include reciprocal renormalization and the ordinary trace formula. -/
def FixedTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (π : G →* (H →L[ℂ] H))
    (_hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (f : G → ℂ) (hf : Integrable f μ)
    (E W : Submodule ℂ H) [CompleteSpace E] [CompleteSpace W]
    (hW : IsIrreducibleInvariantSubspace π W),
    let M := intertwiners π E W hW.2.2.1
    let ρ := restrictAction π W hW.2.2.1
    let X := integratedIsometricAction μ π hn hm f hf
    let XW := W.orthogonalProjectionOnto ∘L X ∘L W.subtypeL
    (Submodule.span ℂ (values π E W hW.2.2.1)).topologicalClosure = E →
    ∀ [FiniteDimensional ℂ M] (S : Submodule ℂ W) [FiniteDimensional ℂ S]
      (hS : ∀ w, XW w ∈ S),
      let τ := fun L : Module.End ℂ W =>
        LinearMap.trace ℂ S ((XW.toLinearMap.codRestrict S hS) ∘ₗ L ∘ₗ S.subtype)
      (∀ (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H) (A : W ≃ₗᵢ[ℂ] W),
        (∀ g x, π (θ g) (U x) = (ω g : ℂ) • U (π g x)) →
        (∀ x ∈ E, U x ∈ E) →
        (∀ g w, ρ (θ g) (A w) = (ω g : ℂ) • A (ρ g w)) →
        let D := E.orthogonalProjectionOnto ∘L X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          E.subtypeL
        IsTraceClass D ∧ ∃ B : Module.End ℂ M,
          (∀ (T : M) w, (B T).val w = U (T.val (A.symm w))) ∧
          operatorTrace D = τ A.toLinearEquiv.toLinearMap * LinearMap.trace ℂ M B ∧
          ∀ c : ℂ, c ≠ 0 →
            (∀ (T : M) w, ((c⁻¹ • B) T).val (c • A w) = U (T.val w)) ∧
            operatorTrace D = τ (c • A.toLinearEquiv.toLinearMap) * LinearMap.trace ℂ M (c⁻¹ • B)) ∧
      (let D := E.orthogonalProjectionOnto ∘L X ∘L E.subtypeL
       IsTraceClass D ∧ operatorTrace D = τ LinearMap.id * (Module.finrank ℂ M : ℂ))

end Langlands.Endoscopy.TwistedDiscrete
