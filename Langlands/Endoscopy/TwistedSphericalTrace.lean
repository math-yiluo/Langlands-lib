import Langlands.TraceFormula.L2Factorization.MultiplicitySpace
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Langlands.Representation.Unitary.IntegratedActionLeftTranslationStatement

/-! # Spherical normalization of a twisted trace on a fixed class -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Endoscopy.TwistedDiscrete

universe u v

/-- Normalize an existing twist on the spherical line as in Mœglin–Waldspurger X.5.1,
vol. 2, p. 1205. For a left invariant test, the model image lies in this line. Compute
both traces on the isotypic space, including the case of a test of mass one supported
on the subgroup. -/
def SphericalFixedTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsMulLeftInvariant] (π : G →* (H →L[ℂ] H))
    (_hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (E W : Submodule ℂ H) [CompleteSpace E] [CompleteSpace W]
    (hW : IsIrreducibleInvariantSubspace π W),
    let M := intertwiners π E W hW.2.2.1
    let ρ := restrictAction π W hW.2.2.1
    (Submodule.span ℂ (values π E W hW.2.2.1)).topologicalClosure = E →
    ∀ [FiniteDimensional ℂ M] (K : Subgroup G) (w₀ : W), ‖w₀‖ = 1 →
      (∀ w : W, (∀ k ∈ K, ρ k w = w) ↔ w ∈ Submodule.span ℂ {w₀}) →
      ∀ (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H) (A : W ≃ₗᵢ[ℂ] W),
      (∀ g, θ g ∈ K ↔ g ∈ K) → (∀ k ∈ K, ω k = 1) →
      (∀ g x, π (θ g) (U x) = (ω g : ℂ) • U (π g x)) →
      (∀ x ∈ E, U x ∈ E) →
      (∀ g w, ρ (θ g) (A w) = (ω g : ℂ) • A (ρ g w)) →
      ∃! c : Circle,
        (∀ w : W, (∀ k ∈ K, ρ k w = w) → (c : ℂ) • A w = w) ∧
        ∃ B : Module.End ℂ M,
          (∀ (T : M) w, (B T).val ((c : ℂ) • A w) = U (T.val w)) ∧
          (∀ T : M, (B T).val w₀ = U (T.val w₀)) ∧
          ∀ (f : G → ℂ) (hf : Integrable f μ), (∀ k ∈ K, ∀ g, f (k * g) = f g) →
          let X := integratedIsometricAction μ π hn hm f hf
          let XW := W.orthogonalProjectionOnto ∘L X ∘L W.subtypeL
          let a := inner ℂ w₀ (XW w₀)
          let D := E.orthogonalProjectionOnto ∘L X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            E.subtypeL
          let D₁ := E.orthogonalProjectionOnto ∘L X ∘L E.subtypeL
          (∀ w, XW w ∈ Submodule.span ℂ {w₀}) ∧
          IsTraceClass D ∧ operatorTrace D = a * LinearMap.trace ℂ M B ∧
          IsTraceClass D₁ ∧ operatorTrace D₁ = a * (Module.finrank ℂ M : ℂ) ∧
          ((∀ᵐ g ∂μ, f g ≠ 0 → g ∈ K) → (∫ g, f g ∂μ) = 1 →
            a = 1 ∧ operatorTrace D = LinearMap.trace ℂ M B ∧
              operatorTrace D₁ = (Module.finrank ℂ M : ℂ))

end Langlands.Endoscopy.TwistedDiscrete
