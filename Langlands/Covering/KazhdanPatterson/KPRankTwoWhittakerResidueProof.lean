import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteFromInputs
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningFamilyLaws
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningSimpleDivisorProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingReduction
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerKFiniteUniformReduction
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteFromGlobal
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction

/-! # The residue of the rank-two finite Whittaker expression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

private theorem rankTwo_perm (w : Equiv.Perm (Fin 2)) {i j : Fin 2} (hij : i < j) :
    w = 1 ∨ w = Equiv.swap i j := by
  have hw := w.injective.ne hij.ne
  by_cases h : w i = i
  · left
    apply Equiv.ext
    intro k
    change w k = k
    rcases (show k = i ∨ k = j by omega) with rfl | rfl <;> omega
  · right
    apply Equiv.ext
    intro k
    rcases (show k = i ∨ k = j by omega) with rfl | rfl
    · rw [Equiv.swap_apply_left]
      omega
    · rw [Equiv.swap_apply_right]
      omega

/-- On the unique positive root divisor, both normalized operators fix every flat value. -/
private theorem rankTwo_divisor {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {A : Type v} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) 2) A} {c : ℤ}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
    {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
    {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K 2 →* D.cocycle.Extension}
    {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ}
    {ε : A →* ℂˣ}
    (hS : KPNormalizedIntertwiningSimpleDivisorProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedIntertwiningDivisorProperties D c hOpen hπ hA σ hσ ε := by
  intro μ hμ N hN ω l hω hl i j hij χ hχ w f hf F hF ν hν hdiv
  have hroot (a b : Fin 2) (hab : a < b) : ∃ η : HeckeCharacter K,
      IsKPRootPowerHeckeCharacter D c ω a b η := by
    rw [show a = i by omega, show b = j by omega]
    exact ⟨χ, hχ⟩
  have fix (p : Equiv.Perm (Fin 2)) : N p (F ν) = F ν := by
    rcases rankTwo_perm p hij with rfl | rfl
    · exact hN.one_flatValue hω hl hroot hf hF hν
    · exact hS μ hμ N hN ω l hω hl i j (by omega) χ hχ f hf F hF ν hν hdiv
  exact (fix _).trans (fix _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Kazhdan–Patterson, Theorem II.3.1. -/
theorem kpRankTwoWhittakerResidueStatement : KPRankTwoWhittakerResidueStatement.{u} := by
  have hRes := kpExceptionalResidueKFiniteFromInputs.{u} kpEisensteinLimitEquivarianceKFinite
    kpExceptionalConstantTermHolomorphyKFinite kpEisensteinConstantTermPrincipleKFinite
  refine kpRankTwoWhittakerResidue_of_rankTwoInputs kpEisensteinContinuationKFinite hRes ?_
  intro K _ _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor D σ hσ _ _ hOpen hπ ε hε j hj
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hroot (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (hω : IsKPEisensteinCharacter D 0 σ ε ω)
      (a b : Fin 2) (hab : a < b) :=
    kpWeil_exists_isKPRootPowerHeckeCharacter hζ 0 hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hab.ne
  have hDiv := rankTwo_divisor (kpNormalizedIntertwiningSimpleDivisor K n hζ 2 0 hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε)
  have hCoef := kpNormalizedCoefficientDivisorProperties_of_operators
    (kpNormalizedIntertwiningExistence K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hDiv
  have hPair := kpIntertwiningDivisorPairingProperties_of_inputs D 0 hOpen hπ hA σ hσ ε
    heckeCompletedLFunctionPoles_proof
    (kpNormalizedIntertwiningCoefficient K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    hCoef hroot (by intro ω χ₁ χ₂ χ₃ a b d hab hbd; omega)
  have hCT := kpContinuedConstantTermKFinite K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  have hNI := kpNormalizedIntertwiningHolomorphyKFinite K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε hε
  have hN := kpNormalizedConstantTermHolomorphyKFiniteProperties_of_inputs D 0 hOpen hπ hA σ hσ ε
    heckeCompletedLFunctionPoles_proof hCT hNI
    (fun μ hμ ω l hω hl a b hab χ hχ w f hf => hPair μ hμ ω l hω hl a b hab χ hχ w f hf.1)
  have hHol := kpEisensteinHolomorphyKFiniteProperties_of_normalizedConstantTerm D 0 hOpen hπ
    hA σ hσ ε kpEisensteinConstantTermPrincipleKFinite hN hroot
  have hU := kpEisensteinUniformHolomorphyKFinite_of_scalar_on_cover K n hζ 2 0 hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε hHol
  refine ⟨?_, Or.inr ?_⟩
  · have h23 := kpEisensteinWhittakerContinuationKFiniteProperties_of_uniform D 0 hOpen hπ hA σ hσ ε
      hU (fun ω _ _ _ hexc χ hχ Λ hΛ =>
        kpWeil_tendsto_normalizingProduct hζ 0 hc ρ hJ s hs hcoeff ω hexc χ hχ Λ hΛ)
    refine kpFiniteWhittakerContinuationKFiniteProperties_of_eisensteinWhittakerOnSections
      D 0 hOpen hπ hA σ hσ ε ?_ j (fun v => (hj v).2)
    intro ω l hω hl χ hχ Λ hΛ
    have H := h23 ω l hω hl χ hχ Λ hΛ
    have he : {f ∈ kpEisensteinSections D 0 σ hOpen hπ hA hσ ω |
        IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K 2) f} =
        (kpArchimedeanFiniteEisensteinSections D σ 0 hOpen hπ hA hσ ω :
          Set (D.cocycle.Extension → ℂ)) :=
      Set.ext fun f => (mem_kpArchimedeanFiniteEisensteinSections D σ 0 hOpen hπ hA hσ).symm
    dsimp only at H
    rw [he] at H
    exact H
  · have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
    have hK := kpExceptionalGlobalKernelKFiniteReduction D 0 hOpen hπ hA σ hσ ε (adeleCovolumeHaar K)
      hU hCT hNI (hRes K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
      kpEisensteinLocalRegularizationKFinite kpEisensteinConstantTermDetectionKFinite hμA
    have hC := kpEisensteinContinuationKFinite K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε
      (adeleCovolumeHaar K) hε hμA
    intro ω l hω hl hexc χ hχ Λ hΛ Eis U hE hm θ hθ
    obtain ⟨Ĩ, hlin, hprop⟩ := exists_longMap_kFinite D 0 hOpen hπ hA σ hσ ω hμA hK hC
      hω hl hexc hχ hΛ hE hm hθ
    intro v Dv hDv P hP g hg
    refine fun μ hμ I hI f hf => ?_
    refine kpArchimedeanFiniteEisensteinSections_le_iSup_range hζ 0 hc ρ hJ s hs hcoeff v hTor
      hOpen hπ hε hω Dv hDv P hP ?_ f hf
    intro T hT
    have hTx := hT.1
    refine ⟨hT, fun z hz => ?_⟩
    with_reducible
      exact (hprop (T z) (hTx z)).2.2.mpr (longMap_eq_zero_kFinite hζ 0 hc ρ hJ s hs hOpen hπ
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
        ω hε hl hexc hlin (fun f hf => (hprop f hf).1) (fun f hf => (hprop f hf).2.1)
        v Dv P hP hg (μ := μ) hμ (I := I) hI (T := T) hT (x := z) hz)

end Langlands.KazhdanPatterson
