import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueFormula
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerComplexData
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerAdditiveData
import Langlands.Covering.KazhdanPatterson.KPRankTwoResidueTorusEquivariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalSphericalAveragingProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionWeilTorus
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPEisensteinExponentExistence
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Reduction of the rank-two Whittaker residue theorem -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

/-- The good-place conductor condition implies triviality on the local integers. -/
theorem kpRankTwoWhittaker_trivial_on_integers {K : Type u} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (v : FinitePlace K) (hv : v ∉ S)
    (y : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) (hy : ‖y‖ ≤ 1) :
    ψ (kpAdeleSingle (.inl v) y) = 1 := by
  have hy' : finitePlaceCompletionRingEquiv v y ∈ v.adicCompletionIntegers K := by
    apply (finitePlaceCompletionRingEquiv_mem_integers_iff v y).mpr
    exact (finitePlaceCompletion_mem_integers_iff_norm_le_one
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) y).mpr hy
  have h := (hψ.2.2.2 v hv _).mpr hy' 1
  rw [OneMemClass.coe_one, mul_one] at h
  exact (congrArg ψ (kpAdeleSingle_inl_eq_finiteAdditiveInclusion v y)).trans h

/-- The five global inputs sufficient for the rank-two residue assertion. -/
def KPRankTwoWhittakerResidueReduction : Prop :=
  KPRankTwoEisensteinWhittakerProductStatement.{u} → KPEisensteinContinuationStatement.{u} →
    KPFiniteWhittakerContinuationStatement.{u} → KPExceptionalResidueStatement.{u} →
    KPThetaFiniteComponentStatement.{u} → KPRankTwoWhittakerResidueStatement.{u}

set_option maxHeartbeats 4000000 in
/-- The rank-two assertion follows from the Eisenstein product and continuation,
finite Whittaker continuation, and the residue and finite component theorems. -/
theorem kpRankTwoWhittakerResidue_of_continuation : KPRankTwoWhittakerResidueReduction.{u} := by
  intro hProduct hEisenstein hContinue hResidue hComponent
    K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  let σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ} :=
    ⟨WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
      WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩
  change KPRankTwoWhittakerResidueAt D σ
  intro _ _ hOpen hπ 𝔄 S h𝔄 hS _ L hI hpow ψ hψ ε ω hω hωex ωStar hStar hB U w₀ F hF hw
    hFt hFu u hu hK μ hμ y hy yh hyh hyhinf
  let := D.adelicTopology
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  -- Character parameters and completed L-functions.
  obtain ⟨l, hl⟩ := kpEisensteinExponentExistence D 0 σ.val hA σ.property hOpen hπ ε ω hω.2.1
  have hroot (i j : Fin 2) (hij : i < j) := kpWeil_exists_isKPRootPowerHeckeCharacter
    hζ 0 hc ρ hJ s hs hcoeff hOpen hπ σ.val σ.property ε ω hω.2.1 hij.ne
  let χ (i j : Fin 2) := if hij : i < j then (hroot i j hij).choose else 1
  have hχ (i j : Fin 2) (hij : i < j) : IsKPRootPowerHeckeCharacter D 0 ω i j (χ i j) := by
    simpa [χ, hij] using (hroot i j hij).choose_spec
  choose Λ hΛ using fun i j => (χ i j).exists_isCompletedLFunction
  -- Choose a continuation and its exceptional residue for this inducing character.
  obtain ⟨Eis, _, Ω, hEis⟩ := hEisenstein K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε
    (adeleCovolumeHaar K) hω.1 (isCovolumeOneAdeleHaar_adeleCovolumeHaar K)
  have he := hEis ω l hω.2.1 hl
  have heq := fun ν hν f hf G hG => (he.1 ν hν f hf G hG).1
  have hmer := fun f hf g => (he.2.1 f hf g).1
  have hr := hResidue K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hω.1 ω l hω.2.1 hl
    hωex χ hχ Λ (fun i j _ => hΛ i j) (Eis ω) (Ω ω) heq hmer
  obtain ⟨θ, hθ⟩ := hr.1
  have hform := hr.2 θ hθ
  let V := kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω
  have hθinv (f) (hf : f ∈ V) : θ f ∈ continuousRationalInvariantFunctions σ.val :=
    ⟨(hform f hf).1.1, (hform f hf).1.2.2.1⟩
  have hθright (f) (hf : f ∈ V) (x : D.cocycle.Extension) :
      θ (fun g => f (g * x)) = fun g => θ f (g * x) := (hform f hf).2 x
  -- Normalize the archimedean factors and evaluate the finite expression.
  obtain ⟨ψ₀, hψcont, hψne, hψK, hψarch, a, ha⟩ := exists_kpRankTwoWhittakerAdditiveData ψ hψ
  obtain ⟨j, hj⟩ := exists_kpRankTwoWhittakerComplexSplitting hζ hc ρ hJ s hs hcoeff hπ
  obtain ⟨k, t, hdiag, hχarch, Jac, hJac⟩ := exists_kpRankTwoWhittakerComplexData D hj hOpen hA
    U ω hω.2.1.1 χ hχ
  have hProd : KPRankTwoEisensteinWhittakerProductAt D σ ε :=
    hProduct K n hζ hc ρ J hJ s hs hcoeff hTor ε hω.1
  have hCor := hContinue K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε j hω.1 hj
  have hL := isOpen_kpRankTwoWhittakerLocalLevel D L hπ hA h𝔄 hI
  have hle := WeilHilbertSymbol.torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus
    hζ 0 hc ρ hJ s hs σ.property
  have hcent (m : D.cocycle.Extension) (hm : m ∈ kpPowerCenterPreimage D 0) (b : Fin 2 → Kˣ) :
      m * σ.val (diagonalMatrixUnits K b) = σ.val (diagonalMatrixUnits K b) * m :=
    kpPowerCenterPreimage_commute_of_hcoeff hζ 0 hc ρ hJ s hs hcoeff m hm _
      (rational_mem_kpAdelicTorusPreimage D σ.val σ.property b)
  have hw' (v : FinitePlace K) : projection (D.localCocycle (.inl v)) (w₀ v) =
      GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm := by
    by_cases hv : v ∈ S
    · exact ((hF 0).2.2 ⟨v, hv⟩).1
    · exact (hw v hv).2
  have hconj := kpRankTwoWhittakerLevels_conj_mem_of_kubota D U L w₀ h𝔄 hS hI hpow u hu hw' hK
  have hres := exists_kpRankTwoWhittakerResidueFormula D hOpen hπ hA σ ε hProd hj L ω l hω hl
    ωStar hStar hB U ψ hψ ψ₀ hψK hψarch a ha w₀ F hF hw u hu μ hμ y hy k t hdiag hL hle hcent
    hconj (by
      intro v hv m hm hnt
      obtain ⟨d, hd⟩ := hm
      exact KPRankTwoGaussExpansion.exists_separating hζ hc ρ hJ s hs hcoeff S L.tameAway hv
        hd.symm hnt) hFu hFt yh hyh hyhinf hψcont hψne hCor hωex χ hχ Λ (fun i j _ => hΛ i j)
    (Eis ω) (Ω ω) heq hmer θ hθ hθinv hθright hχarch Jac hJac
  obtain ⟨R, hR, f, hf, hinv, C, _, hformula⟩ := hres
  have hsupp := IsKPRankTwoWhittakerAnalyticResidue.exists_support D σ U h𝔄 L hI hψ u hu hK
    μ hμ F hF y yh hyh hR
  refine ⟨R, hR, hasKPRankTwoWhittakerResidueProperties_of_eq_mul D σ.property S ω R hsupp C
    (borelWhittakerCoefficient U ψ (θ f)) hformula ?_⟩
  -- The span of the residues is isotypic at every finite place.
  let W := Submodule.span ℂ (θ '' (V : Set _))
  have hW : W ≤ continuousRationalInvariantFunctions σ.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact hθinv g hg
  have hiso := hComponent K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hω.1 ω l hω.2.1 hl
    hωex χ hχ Λ (fun i j _ => hΛ i j) (Eis ω) (Ω ω) heq hmer θ hθ
  have hmem : θ f ∈ W := Submodule.subset_span ⟨f, hf, rfl⟩
  have hφ := (hform f hf).1
  refine exists_forall_borelWhittakerCoefficient_eq_mul_of_kpPowerCenter hζ hc ρ hJ s hs
    σ.val σ.property ε hω.1 hOpen hcoeff ω hω.2.1.1 hω.2.1.2.1 hωex hπ U ψ hψ.1 hψ.2.1
    W hW (by
      intro v
      unfold IsKPFinitePlaceExceptionalIsotypic W V σ D
      with_reducible exact hiso v) hmem ?_ hφ.2.2.2.1 kpExceptionalSphericalAveraging
    S L.tameAway ?_ (kpRankTwoWhittaker_trivial_on_integers hψ) ?_
  · intro b e
    rw [NormalizedTwoCocycle.Extension.mul_inl]
    exact hφ.2.1 b e
  · intro v hv x hx hx'
    let x' := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).symm x
    have hxL : x' ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
      simpa [KPRankTwoWhittakerLevels.localLevel, hv] using hx
    have htr := hω.2.2
    unfold IsTrivialOnKPRankTwoWhittakerLevels at htr
    rw [Subsingleton.elim (Classical.decEq (KTheory.NumberFieldPlace K))
      (inferInstance : DecidableEq (KTheory.NumberFieldPlace K))] at htr
    exact htr v ⟨x', hxL⟩ hx'
  · intro v hv x hx g
    let x' := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).symm x
    exact (congrFun (hθright f hf (D.localEmbedding (.inl v) x')) g).symm.trans
      (congrArg (fun q => θ q g) (funext (hinv v hv x' hx)))

end Langlands.KazhdanPatterson
