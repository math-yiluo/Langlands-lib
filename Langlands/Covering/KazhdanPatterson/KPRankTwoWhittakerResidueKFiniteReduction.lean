import Langlands.Covering.KazhdanPatterson.KPRankTwoProductProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueReduction
import Langlands.Covering.KazhdanPatterson.KPRankTwoTranslatedIsotypy
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueFormulaKFinite
import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteLinearity
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsReduction
import Langlands.Covering.GenuineEnvelopingRightTranslation

/-! # Rank-two Whittaker residue from compact-finite continuation -/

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

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

/-- The four compact-finite inputs sufficient for the rank-two residue assertion. -/
def KPRankTwoWhittakerResidueKFiniteReduction : Prop :=
  KPEisensteinContinuationKFiniteStatement.{u} →
    KPFiniteWhittakerContinuationKFiniteStatement.{u} → KPExceptionalResidueKFiniteStatement.{u} →
    KPThetaFiniteComponentKFiniteStatement.{u} → KPRankTwoWhittakerResidueStatement.{u}

open Filter
open scoped NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The Whittaker continuation and isotypy or factorization inputs need only hold on
rank-two covers with parameter zero. -/
theorem kpRankTwoWhittakerResidue_of_rankTwoInputs :
    KPEisensteinContinuationKFiniteStatement.{u} → KPExceptionalResidueKFiniteStatement.{u} →
    (∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K)),
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
    let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
    let hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
    ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
      [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
      (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
      (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
      (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
      (j : KPComplexPlaceLiftFamily D), IsKPComplexPlaceSplitting D j →
      KPFiniteWhittakerContinuationKFiniteProperties D 0 hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ hσ ε j ∧
      (KPThetaFiniteComponentKFiniteProperties hζ 0 hc ρ hJ s hs hOpen hπ σ hσ ε hε ∨
       KPExceptionalResidueLocalFactorizationKFiniteProperties hζ 0 hc ρ hJ s hs hOpen hπ σ hσ ε hε)) →
    KPRankTwoWhittakerResidueStatement.{u} := by
  intro hEisenstein hResidue hInputs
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
  let M := {f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω |
    IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K 2) f}
  let V := kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω
  have hV : M = (V : Set _) := Set.ext fun f =>
    (mem_kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property
      (ω := ω) (f := f)).symm
  have hm (f) (hf : f ∈ V) : f ∈ M := by rw [hV]; exact hf
  have hθ' : IsKPExceptionalResidue D (V : Set _) Λ (Eis ω) (Ω ω) θ := by
    rw [← hV]
    exact hθ
  have heq' := fun ν hν f (hf : f ∈ V) G hG => heq ν hν f (hm f hf) G hG
  have hmer' := fun f (hf : f ∈ V) g => hmer f (hm f hf) g
  have hform' := fun f (hf : f ∈ V) => hform f (hm f hf)
  have hθinv (f) (hf : f ∈ V) : θ f ∈ continuousRationalInvariantFunctions σ.val :=
    ⟨(hform' f hf).1.1, (hform' f hf).1.2.2.1⟩
  obtain ⟨j, hj⟩ := exists_kpRankTwoWhittakerComplexSplitting hζ hc ρ hJ s hs hcoeff hπ
  have hθright (f) (hf : f ∈ V) (x : kpFiniteAdelicCover D) :
      θ (fun g => f (g * x.val)) = fun g => θ f (g * x.val) :=
    (hform' f hf).2 x.val (hm (fun g => f (g * x.val))
      ⟨kpEisensteinSections_comp_mul_right D 0 hOpen hπ hA σ.val σ.property hf.1 x.val,
        kpRankTwo_isInfiniteCompactFinite_mul_right D hj hf.2 x⟩)
  have hlin := IsKPExceptionalResidue.map_add_smul_kFinite D 0 hOpen hπ hA σ.val σ.property ω
    hω.2.1 hl heq' hmer' (fun i j _ => (hΛ i j).1) hθ'
  -- Normalize the archimedean factors and evaluate the finite expression.
  obtain ⟨ψ₀, hψcont, hψne, hψK, hψarch, a, ha⟩ := exists_kpRankTwoWhittakerAdditiveData ψ hψ
  obtain ⟨k, t, hdiag, hχarch, Jac, hJac⟩ := exists_kpRankTwoWhittakerComplexData D hj hOpen hA
    U ω hω.2.1.1 χ hχ
  have hProd : KPRankTwoEisensteinWhittakerProductAt D σ ε :=
    kpRankTwoEisensteinWhittakerProductStatement K n hζ hc ρ J hJ s hs hcoeff hTor ε hω.1
  have hPair := hInputs K n hζ hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hω.1 j hj
  obtain ⟨hCor, hComponent⟩ := hPair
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
  have hres := exists_kpRankTwoWhittakerResidueFormulaKFinite D hOpen hπ hA σ ε hProd hj L ω l hω hl
    ωStar hStar hB U ψ hψ ψ₀ hψK hψarch a ha w₀ F hF hw u hu μ hμ y hy k t hdiag hL hle hcent
    hconj (by
      intro v hv m hm hnt
      obtain ⟨d, hd⟩ := hm
      exact KPRankTwoGaussExpansion.exists_separating hζ hc ρ hJ s hs hcoeff S L.tameAway hv
        hd.symm hnt) hFu hFt yh hyh hyhinf hψcont hψne hCor hωex χ hχ Λ (fun i j _ => hΛ i j)
    (Eis ω) (Ω ω) heq' hmer' θ hθ' hθinv hθright hlin hχarch Jac hJac
    (fun k s => exists_kpComplexKFiniteFlatFamily_jacquetIntegral_ne_zero k s)
  obtain ⟨R, hR, f, hf, hinv, C, _, hformula⟩ := hres
  let t₀ := y ![a, 1]
  let e := kpRankTwoWhittakerArchimedeanTranslate D t₀
  let φ : D.cocycle.Extension → ℂ := fun g => θ f (g * e)
  have := D.adelic_isTopologicalGroup hOpen
  have hsupp := IsKPRankTwoWhittakerAnalyticResidue.exists_support D σ U h𝔄 L hI hψ u hu hK
    μ hμ F hF y yh hyh hR
  refine ⟨R, hR, hasKPRankTwoWhittakerResidueProperties_of_eq_mul D σ.property S ω R hsupp C
    (borelWhittakerCoefficient U ψ φ) hformula ?_⟩
  by_cases hzero : θ f = 0
  · have hφ : φ = 0 := by unfold φ; rw [hzero]; rfl
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun _ _ => rfl, ?_⟩
    intro h₁ h₂ _ _ hd _
    rw [hφ, borelWhittakerCoefficient_zero_fun, Pi.zero_apply, Pi.zero_apply, mul_zero]
  -- The span of the residues is nonzero and isotypic at every finite place.
  let W := Submodule.span ℂ (θ '' (V : Set _))
  have hW : W ≤ continuousRationalInvariantFunctions σ.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact hθinv g hg
  have hmem : θ f ∈ W := Submodule.subset_span ⟨f, hf, rfl⟩
  have hisoW (v : FinitePlace K) :
      IsKPFinitePlaceExceptionalIsotypic hζ 0 hc ρ hJ s hs ε hω.1 ω v W := by
    rcases hComponent with hiso | hfac
    · have h := hiso ω l hω.2.1 hl
        hωex χ hχ Λ (fun i j _ => hΛ i j) (Eis ω) (Ω ω) heq' hmer' θ hθ'
      unfold IsKPFinitePlaceExceptionalIsotypic W V σ D
      with_reducible exact h v
    intro Dv hDv P hP g hg U' μ' hμ' I hI'
    have h := hfac ω l hω.2.1 hl
      hωex χ hχ Λ (fun i j _ => hΛ i j) (Eis ω) (Ω ω) heq' hmer' θ hθ' v Dv hDv P hP g hg μ' hμ'
    let _ := Dv.topology
    refine isRightTranslationIsotypic_of_factorization _ _ I I.toLinearMap.rangeRestrict
      (LinearMap.surjective_rangeRestrict _) ?_ ?_ V θ hlin.1 hlin.2 ?_ ?_ ⟨f, hf, hzero⟩
    · exact fun g x => Subtype.ext (LinearMap.congr_fun (I.isIntertwining' g) x)
    · exact fun x hx => congrArg Subtype.val hx
    · intro a ha x
      refine hθright a ha ⟨_, ?_⟩
      change AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v 0 hc ρ hJ s hs x)) = 1
      rw [kpFinitePlaceAdelicEmbedding_apply]
      exact infinite_kpNumberFieldAdelicProjection_localEmbedding D v _
    · unfold V σ D
      with_reducible exact h I hI'
  let W' := W.map (Whittaker.rightTranslation ℂ _ e)
  have hW' : W' ≤ continuousRationalInvariantFunctions σ.val := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hW hg
    refine ⟨h.1.comp (continuous_id.mul continuous_const), ?_⟩
    intro γ x
    change g (σ.val γ * x * e) = g (x * e)
    rw [mul_assoc, h.2]
  have hmem' : φ ∈ W' := ⟨θ f, hmem, rfl⟩
  have hφ := (hform' f hf).1
  refine exists_forall_borelWhittakerCoefficient_eq_mul_of_kpPowerCenter hζ hc ρ hJ s hs
    σ.val σ.property ε hω.1 hOpen hcoeff ω hω.2.1.1 hω.2.1.2.1 hωex hπ U ψ hψ.1 hψ.2.1
    W' hW' (fun v => IsKPFinitePlaceExceptionalIsotypic.rankTwo_archimedeanTranslate
      hζ hc ρ hJ s hs ε hω.1 v (hisoW v) t₀) hmem' ?_ (hφ.2.2.2.1.comp_mul_right e)
    kpExceptionalSphericalAveraging S L.tameAway ?_ (kpRankTwoWhittaker_trivial_on_integers hψ) ?_
  · intro b g
    change θ f (g * inl _ b * e) = _
    rw [NormalizedTwoCocycle.Extension.mul_inl]
    change θ f (inl _ b * g * e) = _
    rw [mul_assoc]
    exact hφ.2.1 b (g * e)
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
    let m := D.localEmbedding (.inl v) x'
    have hm' : m ∈ kpFiniteAdelicCover D := infinite_kpNumberFieldAdelicProjection_localEmbedding D v x'
    change θ f (g * m * e) = θ f (g * e)
    have hc' : Commute e m := kpRankTwoWhittakerArchimedeanTranslate_commute D t₀ v x'
    rw [mul_assoc, ← hc'.eq, ← mul_assoc]
    exact (congrFun (hθright f hf ⟨m, hm'⟩) (g * e)).symm.trans
      (congrArg (fun q => θ q (g * e)) (funext (hinv v hv x' hx)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- In the compact-finite reduction, local factorization alone can replace finite component
isotypy because the chosen residue form supplies a witness whenever it is nonzero. -/
theorem kpRankTwoWhittakerResidue_of_component_or_factorization :
    KPEisensteinContinuationKFiniteStatement.{u} →
    KPFiniteWhittakerContinuationKFiniteStatement.{u} → KPExceptionalResidueKFiniteStatement.{u} →
    (KPThetaFiniteComponentKFiniteStatement.{u} ∨ KPExceptionalResidueLocalFactorizationKFiniteStatement.{u}) →
    KPRankTwoWhittakerResidueStatement.{u} := by
  intro hE hW hR hC
  refine kpRankTwoWhittakerResidue_of_rankTwoInputs hE hR ?_
  intro K _ _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor D σ hσ _ _ hOpen hπ ε hε j hj
  refine ⟨hW K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε j hε hj, ?_⟩
  exact hC.imp (fun h => h K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (fun h => h K n hζ 2 0 hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

/-- The rank-two assertion follows from the Eisenstein product and compact-finite continuation,
finite Whittaker continuation, and the residue and finite component theorems. -/
theorem kpRankTwoWhittakerResidue_of_kFiniteContinuation : KPRankTwoWhittakerResidueKFiniteReduction.{u} :=
  fun hE hW hR hC => kpRankTwoWhittakerResidue_of_component_or_factorization hE hW hR (.inl hC)

end Langlands.KazhdanPatterson
