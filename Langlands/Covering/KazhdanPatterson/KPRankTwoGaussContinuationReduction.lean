import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussAnalyticComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Global.AdeleQuotientCompactProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField (IsTotallyComplex)
open KTheory
open Langlands.Global (Adeles FinitePlace AdeleQuotient)
open KPRankTwoGaussExpansion
open scoped Classical NumberField

attribute [local instance] trivialCoefficientAction

universe u

namespace KPRankTwoAdelicCoverData

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  [CompactSpace (AdeleQuotient K)]

omit [IsTotallyComplex K] in
set_option maxHeartbeats 1300000 in
/-- The four global theorems specialize to one rank-two cover. -/
theorem gaussAnalyticInputs_of_statements
    (hE : KPEisensteinContinuationKFiniteStatement.{u})
    (hR : KPExceptionalResidueKFiniteStatement.{u})
    (hW : KPEisensteinWhittakerContinuationKFiniteStatement.{u})
    (hP : KPRankTwoEisensteinWhittakerProductStatement.{u})
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε) : C.GaussAnalyticInputs ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  refine ⟨⟨μ, ?_⟩, ?_, ?_, ?_⟩
  · exact hE K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε μ hε hμ
  · exact hR K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε
  · exact hW K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε
  · exact hP K n hζ C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective ε hε

/-- The two character-dependent inputs to the comparison. The first scales
rationally invariant functions. The second supplies nonvanishing continued
complex factors for every continuous inducing character. -/
def GaussCharacterInputs (ψ : AddChar (Adeles K) Circle) (x : Kˣ) : Prop :=
  C.GaussWhittakerScaling ψ x ∧
  ∀ ω : kpPowerCenterPreimage C.datum 0 →* ℂˣ,
    (letI := C.localTopology; letI := C.datum.adelicTopology; Continuous ω) →
    Nonempty (C.GaussContinuedFamilies ω ψ x)

end KPRankTwoAdelicCoverData

set_option maxHeartbeats 1800000 in
/-- Rank-two Gauss continuation via compact-finite Eisenstein series and
Whittaker coefficients, with rational scaling and nonvanishing complex factors. -/
theorem kpRankTwoGaussDirichletContinuation_of_whittaker
    (hE : KPEisensteinContinuationKFiniteStatement.{u})
    (hR : KPExceptionalResidueKFiniteStatement.{u})
    (hW : KPEisensteinWhittakerContinuationKFiniteStatement.{u})
    (hP : KPRankTwoEisensteinWhittakerProductStatement.{u})
    (hloc : ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
      [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
      (C : KPRankTwoAdelicCoverData hζ) (S : Finset (FinitePlace K)) (ψ : AddChar (Adeles K) Circle),
      IsKPRankTwoGaussAdditiveCharacter ψ S → ∀ x : Kˣ, C.GaussCharacterInputs ψ x) :
    KPRankTwoGaussDirichletContinuationStatement.{u} := by
  intro K _ _ _ n _ hζ S _ htame ε hε ψ hψ X hX φ σ hφ T χ
  let _ := Langlands.Global.compactSpace_adeleQuotient K
  obtain ⟨C⟩ := KPRankTwoAdelicCoverData.nonempty hζ
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  have hε' : Function.Injective (ε⁻¹ : rootsOfUnity n K →* ℂˣ) := fun a b hab => hε (inv_injective (show (ε a)⁻¹ = (ε b)⁻¹ from hab))
  have ha := C.gaussAnalyticInputs_of_statements hE hR hW hP hε'
  let x := Units.mk0 (X : K) (fun h => hX (Subtype.ext h))
  obtain ⟨hscale, hB⟩ := hloc K n hζ C S ψ hψ x
  refine exists_kpGaussNormLineContinuation_of_rebased_comparison hζ htame ε hε ψ hψ X hX hφ T χ ?_
  intro s
  let χs := φ.twistedHeckeExtension χ s
  obtain ⟨I⟩ := C.nonempty_gaussWhittakerInduction htame hψ X hε'
    (fun v => localUpper C.datum (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v))
    (fun v a => C.projection_gaussLocalUpper (.inl v) (Multiplicative.ofAdd a))
    (fun v => C.projection_gaussWeylLift (.inl v)) χs.property (hφ.normTwist s)
  obtain ⟨B⟩ := hB I.omega I.isWhittakerCharacter.2.1.1
  have h := C.hasLocalComparison_of_gaussAnalyticInputs ha χs (hφ.normTwist s) I rfl B hψ T hscale
  have he : (ε⁻¹)⁻¹ = ε := MonoidHom.ext fun a => inv_inv (ε a)
  rw [he] at h
  exact h

end Langlands.KazhdanPatterson
