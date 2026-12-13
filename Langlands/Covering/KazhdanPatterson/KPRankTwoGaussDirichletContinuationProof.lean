import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussCharacterComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussUniform
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteFromInputs
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoProductProof

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory KPRankTwoGaussExpansion
open Langlands.Global (AdeleQuotient)
open scoped Classical NumberField

attribute [local instance] trivialCoefficientAction

universe u

namespace KPRankTwoAdelicCoverData

set_option maxHeartbeats 1600000 in
/-- The four analytic inputs for the cover with twisting parameter zero. -/
theorem gaussAnalyticInputs {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε) : C.GaussAnalyticInputs ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  refine ⟨⟨μ, ?_⟩, ?_, C.gaussWhittakerContinuation hε, ?_⟩
  · exact kpEisensteinContinuationKFinite K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε μ hε hμ
  · have hR := kpExceptionalResidueKFiniteStatement_of_inputs kpEisensteinLimitEquivarianceKFinite
      kpExceptionalConstantTermHolomorphyKFinite kpEisensteinConstantTermPrincipleKFinite
    exact hR K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε
  · exact kpRankTwoEisensteinWhittakerProductStatement K n hζ C.hc C.ρ C.J C.hJ C.split
      C.split_right C.hcoeff torusQuotientProjection_injective ε hε

end KPRankTwoAdelicCoverData

set_option maxHeartbeats 2000000 in
/-- The norm-twisted Gauss series of §II.3 has meromorphic continuation to the
plane, with at most a simple pole at the exceptional character in the indicated region. -/
theorem kpRankTwoGaussDirichletContinuation :
    KPRankTwoGaussDirichletContinuationStatement.{u} := by
  intro K _ _ _ n _ hζ S _ htame ε hε ψ hψ X hX φ σ hφ T χ
  let _ := Langlands.Global.compactSpace_adeleQuotient K
  obtain ⟨C⟩ := KPRankTwoAdelicCoverData.nonempty hζ
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  have hε' : Function.Injective (ε⁻¹ : rootsOfUnity n K →* ℂˣ) :=
    fun a b hab => hε (inv_injective (show (ε a)⁻¹ = (ε b)⁻¹ from hab))
  have ha := C.gaussAnalyticInputs hε'
  let x := Units.mk0 (X : K) (fun h => hX (Subtype.ext h))
  have hscale := C.gaussWhittakerScaling hψ x
  refine exists_kpGaussNormLineContinuation_of_rebased_comparison hζ htame ε hε ψ hψ X hX hφ T χ ?_
  intro s
  let χs := φ.twistedHeckeExtension χ s
  obtain ⟨I⟩ := C.nonempty_gaussWhittakerInduction htame hψ X hε'
    (fun v => localUpper C.datum (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v))
    (fun v a => C.projection_gaussLocalUpper (.inl v) (Multiplicative.ofAdd a))
    (fun v => C.projection_gaussWeylLift (.inl v)) χs.property (hφ.normTwist s)
  obtain ⟨B⟩ := C.nonempty_gaussContinuedFamilies I.omega I.isWhittakerCharacter.2.1.1 hψ x
  have h := C.hasLocalComparison_of_gaussAnalyticInputs ha χs (hφ.normTwist s) I rfl B hψ T hscale
  have he : (ε⁻¹)⁻¹ = ε := MonoidHom.ext fun a => inv_inv (ε a)
  rw [he] at h
  exact h

end Langlands.KazhdanPatterson
