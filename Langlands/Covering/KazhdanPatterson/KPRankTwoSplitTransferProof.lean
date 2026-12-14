import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitTransfer
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralDescent
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Local orbital transfer on the split locus in rank two -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
open TwistedVanDijk Filter HarmonicAnalysis KTheory
open GeneralLinear.BlockShape (singletonLevi singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap inl)
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology unipotentSubgroup_locallyCompact
  unipotentSubgroup_secondCountable integralGL_secondCountable glMeasurableSpace glBorelSpace
  integralGL_compactSpace

namespace SplitTransfer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => TwistedVanDijk.integralGL F r
local notation "B" => singletons r
local notation "U" => GeneralLinear.BlockShape.unipotentSubgroup B F
local notation "μᵤ" => orbitalDescentRadicalHaar (E := F) B
local notation "μₖ" => standardCompactHaar F r
local notation "μ" => Measure.prod μᵤ μₖ

set_option maxHeartbeats 800000 in
private theorem descent (a : Fin r → Fˣ)
    (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a))
    (C : Subgroup G) (f : LeftQuotient C → ℂ) (hf : Continuous f)
    (φ : U × K → ℂ) (hφ : Continuous φ)
    (hs : ∀ p : U × K, f (leftQuotientMap C (p.1.val * p.2.val)) =
      φ (twistedRadicalFibre (1 : F ≃ₐ[F] F) B (singletonLevi F a) p.1, p.2)) :
    (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ) *
      (∫ x, f x ∂radicalCompactQuotientMeasure B C) =
    (kpDiagonalHalfModulus F a : ℂ) * ∫ p, φ p ∂μ := by
  let d := singletonLevi F a
  have hg := leviEmbedding_singletonLevi_eq_diagonalUnits a
  have hd : relativeParabolicDiscriminant B F d ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero B (hg.symm ▸ ha)
  let R := twistedRadicalFibre (1 : F ≃ₐ[F] F) B d
  let q (p : U × K) := leftQuotientMap C (p.1.val * p.2.val)
  have hq : Continuous q := (leftQuotient_isOpenQuotientMap C).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hR : Measurable R := (continuous_twistedRadicalFibre (1 : F ≃ₐ[F] F) B d).measurable
  have hOI : (∫ x, f x ∂radicalCompactQuotientMeasure B C) =
      ∫ p, φ p ∂(((μᵤ).map R).prod μₖ) := by
    change (∫ x, f x ∂(μ).map q) = _
    rw [integral_map hq.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
    have he := Measure.map_prod_map μᵤ μₖ hR (measurable_id (α := K))
    rw [Measure.map_id] at he
    rw [he, integral_map (hR.prodMap measurable_id).aemeasurable
      hφ.stronglyMeasurable.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hs)
  let A := NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F d))
  let M := NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B d : ℝ≥0)
  have hA : A ≠ 0 :=
    fun h => (map_ne_zero (residueAbsoluteNNReal F)).2 hd (NNReal.sqrt_eq_zero.mp h)
  have hpush : (μᵤ).map R = (A⁻¹ * M) • μᵤ := radicalConjugationPushforward F r B μᵤ d hd
  rw [kpWeylDiscriminantFactor_diagonal, hOI, hpush, ← coe_nnreal_smul,
    Measure.prod_smul_left, integral_smul_measure, Complex.real_smul,
    kpDiagonalHalfModulus_eq_sqrt_leviModulus]
  change ((A : ℝ) : ℂ) * (((A⁻¹ * M : ℝ≥0) : ℝ) * (∫ p, φ p ∂μ)) =
    ((M : ℝ) : ℂ) * (∫ p, φ p ∂μ)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← NNReal.coe_mul, mul_inv_cancel_left₀ hA]

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))

private def act (p : σ.Extension × G) : σ.Extension :=
  (sectionMap σ p.2)⁻¹ * p.1 * sectionMap σ p.2

private theorem continuous_act : @Continuous _ _ (@instTopologicalSpaceProd _ _ D.topology _) D.topology
    (act σ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have hp : IsOpenQuotientMap (projection σ) :=
    ⟨projection_surjective σ, D.continuous_projection, D.isOpenMap_projection⟩
  rw [(IsOpenQuotientMap.id.prodMap hp).isQuotientMap.continuous_iff]
  change Continuous (fun p : σ.Extension × σ.Extension =>
    (sectionMap σ (projection σ p.2))⁻¹ * p.1 * sectionMap σ (projection σ p.2))
  simp only [sectionMap_inv_mul_mul_eq_of_projection]
  exact (continuous_snd.inv.mul continuous_fst).mul continuous_snd

private def basePoint (a : Fin r → Fˣ) (p : U × K) : G :=
  p.2.val⁻¹ * (diagonalUnits a * p.1.val) * p.2.val

private theorem continuous_basePoint (a : Fin r → Fˣ) : Continuous (basePoint a) := by
  have hk : Continuous (fun p : U × K => p.2.val) := continuous_subtype_val.comp continuous_snd
  exact (hk.inv.mul (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul hk

private def baseTerm (f : G → ℂ) (a : Fin r → Fˣ) : ℂ :=
  (kpDiagonalHalfModulus F a : ℂ) * ∫ p, f (basePoint a p) ∂μ

private def coverPoint (δ : σ.Extension) (p : U × K) : σ.Extension :=
  act σ (δ * kpBlockRadicalLift σ hn B p.1, p.2.val)

private def coverTerm (ft : σ.Extension → ℂ) (a : Fin r → Fˣ) (δ : σ.Extension) : ℂ :=
  (kpDiagonalHalfModulus F (a ^ n) : ℂ) * ∫ p, ft (coverPoint σ hn δ p) ∂μ

set_option maxHeartbeats 800000 in
private theorem base_eq (a : Fin r → Fˣ)
    (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a))
    (f : G → ℂ) (hf : Continuous f) :
    (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ) *
        orbitalIntegral (diagonalUnits a)
          (radicalCompactQuotientMeasure B (glCentralizer (diagonalUnits a))) f =
      baseTerm f a := by
  let C := glCentralizer (diagonalUnits a)
  let fC := twistedOrbitFunction (MonoidHom.id G) (diagonalUnits a) f
  have hfC : Continuous fC := by
    rw [(leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff]
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  refine descent a ha C fC hfC (f ∘ basePoint a) (hf.comp (continuous_basePoint a)) ?_
  intro p
  change f ((p.1.val * p.2.val)⁻¹ * diagonalUnits a * (p.1.val * p.2.val)) = _
  rw [Function.comp_apply, basePoint, coe_twistedRadicalFibre_one,
    leviEmbedding_singletonLevi_eq_diagonalUnits]
  congr 1
  group

set_option maxHeartbeats 800000 in
private theorem cover_eq (a : Fin r → Fˣ)
    (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n))
    (δ : σ.Extension) (hδ : projection σ δ = diagonalUnits a ^ n)
    (hC : ∀ c ∈ glCentralizer (diagonalUnits a), Commute (sectionMap σ c) δ)
    (ft : σ.Extension → ℂ) (hf : @Continuous _ _ D.topology _ ft) :
    (kpWeylDiscriminantFactor (diagonalUnits a ^ n) : ℂ) *
        coverOrbitalIntegral σ (diagonalUnits a) δ
          (radicalCompactQuotientMeasure B (glCentralizer (diagonalUnits a))) ft =
      coverTerm σ hn ft a δ := by
  let := D.topology
  have := D.isTopologicalGroup
  let d := singletonLevi F (a ^ n)
  have hg : (B).leviEmbedding F d = diagonalUnits a ^ n := by
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits, map_pow]
  have hpt : Continuous (coverPoint σ hn δ) :=
    (continuous_act σ D).comp ((continuous_const.mul
      ((continuous_kpBlockRadicalLift σ hn B D).comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ hC, ← map_pow diagonalUnits]
  refine descent (a ^ n) (by rwa [map_pow]) (glCentralizer (diagonalUnits a)) _
    (continuous_coverOrbitFunction σ D _ _ hC hf) (ft ∘ coverPoint σ hn δ) (hf.comp hpt) ?_
  intro p
  let s := kpBlockRadicalLift σ hn B
  let k := sectionMap σ p.2.val
  have hπ : projection σ (s p.1 * k) = p.1.val * p.2.val := by
    rw [map_mul, projection_kpBlockRadicalLift, NormalizedTwoCocycle.Extension.projection_sectionMap]
  change ft ((sectionMap σ (p.1.val * p.2.val))⁻¹ * δ * sectionMap σ (p.1.val * p.2.val)) =
    ft (k⁻¹ * (δ * s (twistedRadicalFibre (1 : F ≃ₐ[F] F) B d p.1)) * k)
  rw [← hπ, sectionMap_inv_mul_mul_eq_of_projection,
    ← kpBlockRadicalLift_conjugation σ hn B d (hδ.trans hg.symm)]
  congr 1
  unfold s
  group

set_option maxHeartbeats 800000 in
private theorem identity (a : Fin r → Fˣ)
    (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n))
    (δ : σ.Extension) (hδ : projection σ δ = diagonalUnits a ^ n)
    (hC : ∀ c ∈ glCentralizer (diagonalUnits a), Commute (sectionMap σ c) δ)
    (f : G → ℂ) (hf : Continuous f) (ft : σ.Extension → ℂ) (hft : @Continuous _ _ D.topology _ ft)
    (h : coverTerm σ hn ft a δ = baseTerm f a) :
    KPHeckeIntegralIdentity σ f ft (diagonalUnits a) δ := by
  have hpow : Function.Injective (a ^ n) :=
    (kp_isRegularSemisimple_diagonalUnits_iff (a ^ n)).1 (by simpa only [map_pow] using ha)
  have hainj : Function.Injective a := fun i j hij =>
    hpow (show a i ^ n = a j ^ n by rw [hij])
  have hareg := (kp_isRegularSemisimple_diagonalUnits_iff a).2 hainj
  let g := diagonalUnits a
  let C := glCentralizer g
  let e := kpSplitLeviCentralizerEquiv a hainj
  have he (m : (B).Levi F) : (e m).val = (B).leviEmbedding F m :=
    kpSplitLeviCentralizerEquiv_val a hainj m
  have hclosed : IsClosed (C : Set G) :=
    isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
  have hbase := base_eq a hareg f hf
  have hcover := cover_eq σ hn D a ha δ hδ hC ft hft
  intro ν hν hright
  let _ : ν.Regular := hν
  obtain ⟨c, rfl⟩ := exists_nnreal_smul_eq_radicalCompactQuotientMeasure
    B C e he hclosed ν hright
  unfold orbitalIntegral twistedOrbitalIntegral coverOrbitalIntegral
  rw [← coe_nnreal_smul, integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, Complex.real_smul, mul_left_comm _ ((c : ℝ) : ℂ)]
  exact congrArg ((c : ℂ) * ·) (hcover.trans (h.trans hbase.symm))

private theorem uniform_left {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (f : SchwartzBruhat Z) (j : X × Y → Z) (hj : Continuous j) (x : X) :
    ∀ᶠ t in 𝓝 x, ∀ k : Y, ∀ z, f (j (t, k) * z) = f (j (x, k) * z) := by
  classical
  obtain ⟨L, -, -, hL⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Z {f} ⊤
  have he : ∀ᶠ t in 𝓝 x, ∀ k ∈ (Set.univ : Set Y), j (t, k) * (j (x, k))⁻¹ ∈ L := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    exact ((hj.mul (hj.comp (continuous_const.prodMk continuous_snd)).inv).continuousAt
      (x := (x, k))).preimage_mem_nhds (L.isOpen.mem_nhds (by simp))
  filter_upwards [he] with t ht
  intro k z
  have h := (hL f (Finset.mem_singleton_self f)).1 ⟨_, ht k trivial⟩ (j (x,k) * z)
  simpa only [Subgroup.coe_mk, mul_assoc, inv_mul_cancel_left] using h

private theorem modulus_ne_zero (a : Fin r → Fˣ) : (kpDiagonalHalfModulus F a : ℂ) ≠ 0 := by
  have hpos : 0 < kpDiagonalHalfModulus F a := by
    unfold kpDiagonalHalfModulus
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs
    · exact Real.sqrt_pos.2 ((LocalField.residueNormalizedAbsoluteValue F).pos_iff.2
        (div_ne_zero (a i).ne_zero (a j).ne_zero))
    · exact zero_lt_one
  exact_mod_cast hpos.ne'

private theorem modulus_eventually (a : Fin r → Fˣ) :
    ∀ᶠ b in 𝓝 a, kpDiagonalHalfModulus F b = kpDiagonalHalfModulus F a := by
  let v := ValuativeRel.valuation F
  have hu : ∀ᶠ b in 𝓝 a, ∀ i, (b i / a i) ∈ FML.unitGroup F := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun b : Fin r → Fˣ => ((b i / a i : Fˣ) : F)) :=
      Units.continuous_val.comp ((continuous_apply i).div_const _)
    filter_upwards [(hc.tendsto a).eventually (v.locally_const (v.ne_zero_iff.mpr
      (a i / a i).ne_zero))] with b hb
    apply (Valuation.mem_unitGroup_iff F v _).2
    simpa only [div_self', Units.val_one, map_one] using hb
  filter_upwards [hu] with b hb
  have he (i) : LocalField.residueNormalizedAbsoluteValue F (b i) =
      LocalField.residueNormalizedAbsoluteValue F (a i) := by
    have h := LocalField.residueNormalizedAbsoluteValue_unit F _ (hb i)
    rw [Units.val_div_eq_div_val, map_div₀] at h
    exact (div_eq_one_iff_eq ((LocalField.residueNormalizedAbsoluteValue F).pos_iff.2
      (a i).ne_zero).ne').1 h
  simp only [kpDiagonalHalfModulus, map_div₀, he]

private theorem base_eventually (f : SchwartzBruhat G) (a : Fin r → Fˣ) :
    ∀ᶠ b in 𝓝 a, baseTerm f b = baseTerm f a := by
  let j (p : (Fin r → Fˣ) × K) := p.2.val⁻¹ * diagonalUnits p.1
  have hj : Continuous j := (continuous_subtype_val.comp continuous_snd).inv.mul
    ((GeneralLinear.continuous_diagonalUnits r).comp continuous_fst)
  filter_upwards [modulus_eventually a, uniform_left f j hj a] with b hm hb
  rw [baseTerm, baseTerm, hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simpa only [basePoint, j, mul_assoc] using hb p.2 (p.1.val * p.2.val)

private theorem cover_eventually (d : (Fin r → Fˣ) → σ.Extension)
    (hd : @Continuous _ _ _ D.topology d) (a : Fin r → Fˣ) :
    letI := D.topology
    ∀ ft : SchwartzBruhat σ.Extension,
      ∀ᶠ b in 𝓝 a, coverTerm σ hn ft b (d b) = coverTerm σ hn ft a (d a) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ft
  let j (p : (Fin r → Fˣ) × K) := act σ (d p.1, p.2.val)
  have hj : Continuous j := (continuous_act σ D).comp
    ((hd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  filter_upwards [((continuous_pow n).tendsto a).eventually (modulus_eventually (a ^ n)),
    uniform_left ft j hj a] with b hm hb
  rw [coverTerm, coverTerm, hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simpa only [coverPoint, j, act, mul_assoc, mul_inv_cancel_left] using
    hb p.2 (act σ (kpBlockRadicalLift σ hn B p.1, p.2.val))

open scoped Pointwise in
private theorem prescribe (a : Fin r → Fˣ) (z : ℂ) :
    ∃ f : SchwartzBruhat G, baseTerm f a = z := by
  let S : Set G := (fun k => diagonalUnits a * k) '' (K : Set G)
  have hs : IsCompact S := (isCompact_integralGL r).image (continuous_const.mul continuous_id)
  have ho : IsOpen S := isOpenMap_mul_left _ _ (isOpen_integralGL r)
  let T := basePoint a ⁻¹' S
  have ht : IsOpen T := ho.preimage (continuous_basePoint a)
  have hne : T.Nonempty := by
    refine ⟨(1,1), 1, (K).one_mem, ?_⟩
    simp [basePoint]
  have htc : IsCompact T := by
    let W : Set G := ({(diagonalUnits a)⁻¹} * (K : Set G) * S) * (K : Set G)⁻¹
    have hw : IsCompact W := ((isCompact_singleton.mul (isCompact_integralGL r)).mul hs).mul
      (isCompact_integralGL r).inv
    have hu := ((B).isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage hw
    refine (hu.prod (isCompact_univ (X := K))).of_isClosed_subset
      (hs.isClosed.preimage (continuous_basePoint a)) ?_
    intro p hp
    refine ⟨?_, trivial⟩
    change p.1.val ∈ W
    exact Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr
      ⟨_, Set.mem_singleton _, _, p.2.property, rfl⟩, _, hp, rfl⟩,
      _, Set.inv_mem_inv.mpr p.2.property, by unfold basePoint; group⟩
  have hpos : 0 < (μ).real T := ENNReal.toReal_pos (ht.measure_pos μ hne).ne'
    htc.measure_lt_top.ne
  let φ := Hecke.TestFunction.characteristic ⟨hs.isClosed, ho⟩ hs
  have hv : (∫ p, φ (basePoint a p) ∂μ) = ((μ).real T : ℂ) := by
    have he (p : U × K) : φ (basePoint a p) = T.indicator (fun _ => (1 : ℂ)) p := by
      exact (Set.indicator_comp_right (basePoint a) (g := fun _ => (1 : ℂ))).symm
    simp only [he, integral_indicator_const _ ht.measurableSet, Complex.real_smul, mul_one]
  have h0 : baseTerm φ a ≠ 0 := by
    rw [baseTerm, hv]
    exact mul_ne_zero (modulus_ne_zero a) (Complex.ofReal_ne_zero.mpr hpos.ne')
  let c := z / baseTerm φ a
  refine ⟨c • φ, ?_⟩
  change (kpDiagonalHalfModulus F a : ℂ) * (∫ p, c * φ (basePoint a p) ∂μ) = z
  rw [integral_const_mul, mul_left_comm]
  exact div_mul_cancel₀ _ h0

private theorem projected_test [NeZero n] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    ∀ ft : SchwartzBruhat σ.Extension, ∃ t : SchwartzBruhat σ.Extension,
      (fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F, (ε.val z : ℂ) * ft (inl σ z * y)) = ⇑t := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  let := Fintype.ofFinite (rootsOfUnity n F)
  intro ft
  refine ⟨(n : ℂ)⁻¹ • ∑ z : rootsOfUnity n F,
    (ε.val z : ℂ) • Hecke.TestFunction.leftTranslate (inl σ z)⁻¹ ft, ?_⟩
  funext y
  let ev : SchwartzBruhat σ.Extension →ₗ[ℂ] ℂ :=
    (LinearMap.proj y).comp (schwartzBruhatSubmodule σ.Extension).subtype
  rw [finsum_eq_sum_of_fintype]
  symm
  change ev ((n : ℂ)⁻¹ • ∑ z : rootsOfUnity n F, (ε.val z : ℂ) •
    Hecke.TestFunction.leftTranslate (inl σ z)⁻¹ ft) = _
  rw [map_smul, _root_.map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [ev, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
    Hecke.TestFunction.leftTranslate_apply, inv_inv]

set_option maxHeartbeats 1000000 in
private theorem torus {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (hκ : ∀ t u : Fin r → Fˣ, κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u) :
    ∀ Dτ : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H 0))),
    letI := Dτ.topology
    ∀ (ft : SchwartzBruhat (κ.pointwiseMul (determinantTwist H 0)).Extension) (a : Fin r → Fˣ),
      ∃ f : SchwartzBruhat (GeneralLinear r F), ∀ᶠ b in 𝓝 a,
        JacquetLanglands.IsRegularSemisimple (diagonalUnits b ^ n) →
        KPHeckeIntegralIdentity (κ.pointwiseMul (determinantTwist H 0)) f ft (diagonalUnits b) (kpTwistedStarMap hn κ H 0 (diagonalUnits b)) := by
  let τ := κ.pointwiseMul (determinantTwist H 0)
  intro Dτ
  let := Dτ.topology
  intro ft a
  have hτ (b d : Fin r → Fˣ) : τ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d := by
    dsimp only [τ]
    rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply, zpow_zero, mul_one]
  let d (b : Fin r → Fˣ) := sectionMap τ (diagonalUnits (b ^ n))
  have hd : Continuous d := continuous_subtype_val.comp (continuous_subtype_val.comp
    (continuous_kpTorusPowerSection τ H 0 hA hτ Dτ hn))
  obtain ⟨f, hf⟩ := prescribe a (coverTerm τ hn ft a (d a))
  refine ⟨f, ?_⟩
  filter_upwards [cover_eventually τ hn Dτ d hd a ft, base_eventually f a] with b ht hb
  intro hr
  refine identity τ hn Dτ b hr _ (projection_kpTwistedStarMap hn κ H 0 _) ?_
    f f.continuous ft ft.continuous ?_
  · intro x hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    apply commute_kpTwistedStarMap_of_commute_projection
    rw [NormalizedTwoCocycle.Extension.projection_sectionMap]
    exact hx
  · have hinj := (kp_isRegularSemisimple_diagonalUnits_iff (b ^ n)).1 (by rwa [map_pow])
    rw [kpTwistedStarMap_diagonalUnits hn hζ hA κ H 0 (Or.inr hH) hκ b hinj, hb, hf]
    exact ht

section RankTwo

variable [CharZero F]

omit [CharZero F] in
private theorem open_val : IsOpenMap (Units.val : Fˣ → F) := by
  let : NontriviallyNormedField F := GaloisCohomology.Local.nontriviallyNormedField F
  have : CompleteSpace F := GaloisCohomology.Local.completeSpace_nontriviallyNormedField F
  exact Units.isOpenMap_val

private theorem open_sq : IsOpenMap (fun x : Fˣ => (x : F) ^ 2) := by
  have hp := isOpenMap_of_comp_eq_pow (powMonoidHom 2 : Fˣ →* Fˣ) (MonoidHom.id Fˣ)
    continuous_id (fun _ => rfl) (localFieldPowerMapOpenAtOne_units 2 (by norm_num))
  simpa only [Function.comp_def, powMonoidHom_apply, Units.val_pow_eq_pow_val] using
    open_val.comp hp

private def entries (v : Fˣ × Fˣ) : Fin 2 → Fˣ := ![v.1, v.2]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem continuous_entries : Continuous (entries (F := F)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonalize (x : GeneralLinear 2 F) (a : F) (b : Fˣ)
    (hx : kpRankTwoParameters x = (a, (b : F) ^ 2))
    (v : Fˣ × Fˣ) (h₁ : (v.1 : F) = a + b) (h₂ : (v.2 : F) = a - b) :
    ∃ g : GeneralLinear 2 F, g⁻¹ * x * g = diagonalUnits (entries v) := by
  have hne : v.1 ≠ v.2 := by
    intro h
    have he := congrArg Units.val h
    rw [h₁, h₂] at he
    apply b.ne_zero
    linear_combination he / 2
  have hi : Function.Injective (entries v) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [entries, hne, Ne.symm hne]
  have hs := (kp_isRegularSemisimple_diagonalUnits_iff (entries v)).2 hi
  have hx₁ : x.val.trace / 2 = a := congrArg Prod.fst hx
  have hx₂ : (x.val.trace / 2) ^ 2 - x.val.det = (b : F) ^ 2 := congrArg Prod.snd hx
  rw [hx₁] at hx₂
  have hc : x.val.charpoly = (diagonalUnits (entries v)).val.charpoly := by
    have htr : x.val.trace = (diagonalUnits (entries v)).val.trace := by
      rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.trace_fin_two (Matrix.diagonal _)]
      simp [entries, h₁, h₂]
      linear_combination 2 * hx₁
    have hdet : x.val.det = (diagonalUnits (entries v)).val.det := by
      rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]
      simp [entries, h₁, h₂]
      linear_combination -hx₂
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
  obtain ⟨g, hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hs hc
  have he : g * diagonalUnits (entries v) * g⁻¹ = x := Units.ext hg
  refine ⟨g, ?_⟩
  rw [← he]
  group

private theorem parametrize (p : F × F) (hp : p.1 ^ 2 - p.2 ≠ 0)
    (hd : p.2 ≠ 0) (hs : IsSquare p.2) :
    ∃ a : Fin 2 → Fˣ, ∀ P : (Fin 2 → Fˣ) → Prop, (∀ᶠ t in 𝓝 a, P t) →
      ∀ᶠ q in 𝓝 p, ∀ x : GeneralLinear 2 F, kpRankTwoParameters x = q →
        ∃ (g : GeneralLinear 2 F) (t : Fin 2 → Fˣ), g⁻¹ * x * g = diagonalUnits t ∧ P t := by
  obtain ⟨b, hb⟩ := hs
  rw [← pow_two] at hb
  have hb₀ : b ≠ 0 := by intro h; simp [h, hb] at hd
  have hprod : (p.1 + b) * (p.1 - b) ≠ 0 := by rwa [← sq_sub_sq, ← hb]
  let u := Units.mk0 b hb₀
  let v : Fˣ × Fˣ := (Units.mk0 (p.1 + b) (left_ne_zero_of_mul hprod),
    Units.mk0 (p.1 - b) (right_ne_zero_of_mul hprod))
  refine ⟨entries v, ?_⟩
  intro P hP
  let A : Set (Fˣ × Fˣ) := {w | P (entries w)}
  have hA : A ∈ 𝓝 v := (continuous_entries.tendsto v).eventually hP
  let V := Prod.map (Units.val : Fˣ → F) (Units.val : Fˣ → F) '' A
  let j (p : F × Fˣ) := (p.1 + (p.2 : F), p.1 - (p.2 : F))
  have hj : Continuous j := (continuous_fst.add (Units.continuous_val.comp continuous_snd)).prodMk
    (continuous_fst.sub (Units.continuous_val.comp continuous_snd))
  have hv : V ∈ 𝓝 (j (p.1, u)) := (open_val.prodMap open_val).image_mem_nhds hA
  let l := Prod.map (id : F → F) (fun x : Fˣ => (x : F) ^ 2)
  have hl : IsOpenMap l := IsOpenMap.id.prodMap open_sq
  have he : l (p.1,u) = p := Prod.ext rfl hb.symm
  have hn := hl.image_mem_nhds ((hj.tendsto (p.1, u)) hv)
  rw [he] at hn
  filter_upwards [hn] with q hq
  obtain ⟨⟨c, d⟩, ⟨w, hw, hwd⟩, rfl⟩ := hq
  intro x hx
  obtain ⟨g, hg⟩ := diagonalize x c d hx w (congrArg Prod.fst hwd) (congrArg Prod.snd hwd)
  exact ⟨g, entries w, hg, hw⟩

end RankTwo

end SplitTransfer

set_option maxHeartbeats 1000000 in
/-- The diagonal constant terms extend across collisions of the powers. Prescribing
one value on the linear side gives matching on a split parameter neighborhood. -/
theorem kpRankTwoSplitTransfer : KPRankTwoSplitTransferStatement := by
  intro F _ _ _ _ _ n _ _ hζ hn hA H hH hc ψ hψ κ τ D ε
  let := D.topology
  intro ft p hp hsplit
  obtain ⟨hd, hs, -⟩ := hsplit
  obtain ⟨a, ha⟩ := SplitTransfer.parametrize p hp hd hs
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    rw [hH, inv_inv]
    exact hilbertNormResidue_mul_swap hζ x y
  have hκ (b d : Fin 2 → Fˣ) : κ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew b d
  obtain ⟨t, ht⟩ := SplitTransfer.projected_test τ D ε ft
  obtain ⟨f, hf⟩ := SplitTransfer.torus hn hζ hA κ H hH hκ D t a
  refine ⟨f, ?_⟩
  filter_upwards [ha _ hf] with q hq
  intro x hx hr
  obtain ⟨g, b, hg, hb⟩ := hq x hx
  rw [ht]
  apply kpHeckeIntegralIdentity_of_conj hn κ H 0 g x f t
  rw [hg]
  apply hb
  rw [← hg]
  have he : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
    simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
  rw [he]
  exact isRegularSemisimple_conj hr g

end Langlands.KazhdanPatterson
