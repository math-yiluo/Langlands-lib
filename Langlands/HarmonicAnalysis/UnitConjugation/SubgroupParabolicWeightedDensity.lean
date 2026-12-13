import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicWeightedDensity

/-! # Weighted parabolic induction with a smaller compact averaging subgroup -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Filter Function MeasureTheory Module Set _root_.Topology
open LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top)
open scoped ENNReal NNReal

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [IsModuleTopology F A] [IsUltrametricDist A] [MeasurableSpace A] [BorelSpace A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "wη" => adjointEtaWeight F

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace (Subalgebra.centralizer F
  (Set.singleton e))ˣ] [BorelSpace (Subalgebra.centralizer F (Set.singleton e))ˣ]

/-- The compactly averaged constant term transports compact weighted bounds on a Levi
density to compact weighted bounds on a locally integrable ambient density. -/
def SubgroupParabolicWeightedDensity (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (hK : IsCompact (K : Set Aˣ)) (μG : Measure Aˣ) (μL : Measure Leviˣ)
    (μ : AdditiveHaarMeasure A) (μM : AdditiveHaarMeasure Levi)
    (ν : Measure Upper) (θ : Levi → ℂ) : Prop :=
  have := ‹ProperSpace F›
  have := ‹IsSemisimpleRing A›
  have := ‹IsModuleTopology F A›
  have := ‹IsUltrametricDist A›
  have := ‹CharZero F›
  have := ‹BorelSpace A›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace Leviˣ›
  ∀ [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μL.IsHaarMeasure] [ν.IsAddHaarMeasure],
  ∀ K₁ : OpenSubgroup Aˣ, K ≤ K₁ → IsCompact (K₁ : Set Aˣ) →
  (∀ g : Aˣ, ∃ p ∈ parabolicUnits F he, ∃ k ∈ K₁, g = p * k) →
  (∃ x : Levi, (x : A) ∈ regularSet F A) →
  LocallyIntegrable θ μM.measure →
  (∀ L : Set Levi, IsCompact L → ∃ C : ℝ, ∀ y ∈ L, ‖θ y‖ * wη y ≤ C) →
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  letI : μK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μG K.isOpen.isOpenEmbedding_subtypeVal
  ∃ r : A → ℂ, LocallyIntegrable r μ.measure ∧
    (∀ f : SchwartzBruhat A, (∫ x, r x * f x ∂μ.measure) =
      ∫ y, θ y * parabolicConstantTerm F he ν
        (compactConjugationAverage (K : Set Aˣ) hK μK f) y ∂μM.measure) ∧
    ∀ L : Set A, IsCompact L → ∃ C : ℝ, ∀ x ∈ L, ‖r x‖ * wη x ≤ C

private theorem lintegral_prod_subtype_mono {X Y G : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    (α : Measure X) (ν : Measure Y) [SFinite ν] (μ : Measure G) {s t : Set G}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (σ : Measure s) (τ : Measure t) [SFinite σ] [SFinite τ]
    (hσ : σ.map Subtype.val = μ.restrict s) (hτ : τ.map Subtype.val = μ.restrict t)
    (φ : X → Y → G → ℝ≥0∞)
    (hm : Measurable (fun p : X × (Y × s) => φ p.1 p.2.1 p.2.2.val))
    (hn : Measurable (fun p : X × (Y × t) => φ p.1 p.2.1 p.2.2.val)) :
    (∫⁻ p : X × (Y × s), φ p.1 p.2.1 p.2.2.val ∂α.prod (ν.prod σ)) ≤
      ∫⁻ p : X × (Y × t), φ p.1 p.2.1 p.2.2.val ∂α.prod (ν.prod τ) := by
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hn.aemeasurable]
  apply lintegral_mono
  intro x
  have hm' : Measurable (fun p : Y × s => φ x p.1 p.2.val) :=
    hm.comp (measurable_prodMk_left (x := x))
  have hn' : Measurable (fun p : Y × t => φ x p.1 p.2.val) :=
    hn.comp (measurable_prodMk_left (x := x))
  change (∫⁻ p : Y × s, φ x p.1 p.2.val ∂ν.prod σ) ≤ ∫⁻ p : Y × t, φ x p.1 p.2.val ∂ν.prod τ
  rw [lintegral_prod _ hm'.aemeasurable, lintegral_prod _ hn'.aemeasurable]
  apply lintegral_mono
  intro y
  change (∫⁻ k : s, φ x y k.val ∂σ) ≤ ∫⁻ k : t, φ x y k.val ∂τ
  rw [← (MeasurableEmbedding.subtype_coe hs).lintegral_map (μ := σ) (φ x y),
    ← (MeasurableEmbedding.subtype_coe ht).lintegral_map (μ := τ) (φ x y), hσ, hτ]
  exact lintegral_mono' (Measure.restrict_mono hst le_rfl) le_rfl

set_option maxHeartbeats 2100000 in
theorem subgroupParabolicWeightedDensity (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (hK : IsCompact (K : Set Aˣ)) (μG : Measure Aˣ) (μL : Measure Leviˣ)
    (μ : AdditiveHaarMeasure A) (μM : AdditiveHaarMeasure Levi)
    (ν : Measure Upper) (θ : Levi → ℂ) :
    SubgroupParabolicWeightedDensity F he K hK μG μL μ μM ν θ := by
  classical
  intro _ _ _ _ K₁ hKK hK₁ hfac ⟨X,hX⟩ hθ hθw
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  have : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let β := μ.measure
  let α := μM.measure
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μG K.isOpen.isOpenEmbedding_subtypeVal
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  let Φ := parabolicConjugationPoint F (e := e) K
  have hΦ : Measurable Φ := (continuous_parabolicConjugationPoint F K).measurable
  let sourceMeasure := α.prod (ν.prod μK)
  let δ (p : Levi × (Upper × K)) := upperAdjointModulus F p.1
  have hδ : Measurable δ := (measurable_upperAdjointModulus F).comp measurable_fst
  obtain ⟨D, hD, hVolume₁⟩ := idempotentParabolicVolume F he K₁ μG μL α β ν
    inferInstance inferInstance inferInstance inferInstance inferInstance hK₁ hfac ⟨X,hX⟩
  have hVolume (g : A → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, δ p * g (Φ p) ∂sourceMeasure) ≤ D * ∫⁻ a, g a ∂β := by
    apply le_trans _ (hVolume₁ g hg)
    let μ₁ := μG.comap (K₁.toSubgroup.subtype : K₁ →* Aˣ)
    have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
    have : μ₁.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
      (f := K₁.toSubgroup.subtype) μG K₁.isOpen.isOpenEmbedding_subtypeVal
    have : IsFiniteMeasure μ₁ := ⟨isCompact_univ.measure_lt_top⟩
    let φ (y : Levi) (n : Upper) (k : Aˣ) := upperAdjointModulus F y *
      g (((k⁻¹ : Aˣ) : A) * ((y : A) + (n : A)) * (k : A))
    have hm (J : OpenSubgroup Aˣ) : Measurable (fun p : Levi × (Upper × J) =>
        φ p.1 p.2.1 p.2.2.val) :=
      ((measurable_upperAdjointModulus F).comp measurable_fst).mul
        (hg.comp (continuous_parabolicConjugationPoint F J).measurable)
    exact lintegral_prod_subtype_mono α ν μG K.isOpen.measurableSet K₁.isOpen.measurableSet
      hKK μK μ₁ (map_comap_subtype_coe K.isOpen.measurableSet μG)
      (map_comap_subtype_coe K₁.isOpen.measurableSet μG) φ (hm K) (hm K₁)
  have hReg : ∀ᵐ p ∂sourceMeasure, (p.1 : A) ∈ regularSet F A := by
    apply (Measure.ae_prod_iff_ae_ae (((isOpen_regularSet F A).preimage
      continuous_subtype_val).measurableSet.preimage measurable_fst)).mpr
    exact (ambientRegular_ae_levi F X hX α).mono fun _ hy => Eventually.of_forall fun _ => hy
  have hδ₀ : ∀ᵐ p ∂sourceMeasure, δ p ≠ 0 := hReg.mono fun p hp => absE_ne_zero (fun hz =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr
      (upperCornerAdjoint_bijective_of_mem_regularSet F he p.1 hp).injective))
  have hAC := Distribution.map_absolutelyContinuous_of_lintegral_le hΦ hδ hδ₀ hVolume
  obtain ⟨r, hr, hR⟩ := idempotentParabolicAveragedDensity F he K hK hVal μG μ μM ν θ hθ
  have hPair (f : SchwartzBruhat A) :
      (∫ a, r a * f a ∂β) = ∫ p, θ p.1 * f (Φ p) ∂sourceMeasure :=
    (hR f).trans (integral_parabolicAveragedConstantTerm F he K hK μK μM ν θ hθ f)
  have hw : Continuous (wη : A → ℝ) := by
    change Continuous (fun y : A => Real.sqrt (absE (adjointEta F y)).toReal)
    simp_rw [absE_toReal_eq_residueNormalizedAbsoluteValue]
    exact Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (continuous_adjointEta F A))
  have hWeight (p : Levi × (Upper × K)) (hp : (p.1 : A) ∈ regularSet F A) :
      wη (Φ p) = wη p.1 * (δ p).toReal := by
    change Real.sqrt (absE (adjointEta F (Φ p))).toReal = _
    rw [parabolicConjugationPoint_eta F he K p hp, adjointEtaAbs_idempotent F he p.1 hp,
      ENNReal.toReal_mul, ENNReal.toReal_pow, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_sq ENNReal.toReal_nonneg]
    rfl
  have hEach : ∀ L : Set A, IsCompact L → ∃ C : ℝ, ∀ᵐ a ∂β.restrict L, ‖r a‖ * wη a ≤ C := by
    intro L hL
    obtain ⟨J,hJ,hJo,hLJ⟩ := CompactOpenExhaustion.exists_superset L hL
    let Q : Set A := J
    have hQ : IsCompact Q := hJ
    have hQo : IsOpen Q := hJo
    have hLQ : L ⊆ Q := hLJ
    have hQc : IsClopen Q := ⟨hQ.isClosed,hQo⟩
    let βQ := β.restrict Q
    have : IsFiniteMeasure βQ := isFiniteMeasure_restrict.mpr hQ.measure_ne_top
    let sourceOnQ := sourceMeasure.restrict (Φ ⁻¹' Q)
    have hACOnQ : sourceOnQ.map Φ ≪ βQ := by
      change (sourceMeasure.restrict (Φ ⁻¹' Q)).map Φ ≪ β.restrict Q
      rw [← Measure.restrict_map hΦ hQo.measurableSet]
      exact hAC.restrict Q
    let E := parabolicFourierHomeomorph F he
    let T (a : A × K) := E.symm (conjugationHomeomorph a.2.val a.1)
    have hKval : Continuous (fun a : A × K => a.2.val) := continuous_subtype_val.comp continuous_snd
    have hT : Continuous T := E.symm.continuous.comp
      (((Units.continuous_val.comp hKval).mul continuous_fst).mul (Units.continuous_coe_inv.comp hKval))
    have hId (p : Levi × (Upper × K)) : T (Φ p,p.2.2) = ((p.1,p.2.1),0) := by
      have hp : Φ p = (conjugationHomeomorph p.2.2.val).symm (E ((p.1,p.2.1),0)) := by
        rw [show E ((p.1,p.2.1),0) = (p.1 : A) + (p.2.1 : A) by simp [E]]
        rfl
      change E.symm (conjugationHomeomorph p.2.2.val (Φ p)) = _
      rw [hp, (conjugationHomeomorph p.2.2.val).apply_symm_apply, E.symm_apply_apply]
    let B := (fun a => (T a).1.1) '' (Q ×ˢ (univ : Set K))
    let U := (fun a => (T a).1.2) '' (Q ×ˢ (univ : Set K))
    have hB : IsCompact B := (hQ.prod isCompact_univ).image hT.fst.fst
    have hU : IsCompact U := (hQ.prod isCompact_univ).image hT.fst.snd
    have hBU (p : Levi × (Upper × K)) (hp : Φ p ∈ Q) : p.1 ∈ B ∧ p.2.1 ∈ U := by
      exact ⟨⟨(Φ p,p.2.2),⟨hp,mem_univ _⟩,congrArg (fun a => a.1.1) (hId p)⟩,
        ⟨(Φ p,p.2.2),⟨hp,mem_univ _⟩,congrArg (fun a => a.1.2) (hId p)⟩⟩
    have : IsFiniteMeasure (ν.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_ne_top
    have hBox : IntegrableOn (fun p : Levi × (Upper × K) => θ p.1) (B ×ˢ (U ×ˢ univ)) sourceMeasure := by
      rw [IntegrableOn, show sourceMeasure = α.prod (ν.prod μK) from rfl, ← Measure.prod_restrict,
        ← Measure.prod_restrict, Measure.restrict_univ]
      exact (hθ.integrableOn_isCompact hB).comp_fst ((ν.restrict U).prod μK)
    let f₀ (p : Levi × (Upper × K)) := θ p.1
    have hf₀ : Integrable f₀ sourceOnQ := hBox.mono_set fun p hp =>
      ⟨(hBU p hp).1,(hBU p hp).2,mem_univ _⟩
    obtain ⟨B₀,hB₀⟩ := hθw B hB
    let c : ℝ≥0∞ := ENNReal.ofReal (max B₀ 0)
    let w := Q.indicator (wη : A → ℝ)
    have hwm : Measurable w := hw.measurable.indicator hQo.measurableSet
    have hw₀ (a : A) : 0 ≤ w a := indicator_nonneg (fun y _ => adjointEtaWeight_nonneg F y) a
    obtain ⟨b,hb⟩ : ∃ b : ℝ, ∀ a ∈ Q, wη a ≤ b := by
      obtain ⟨b,hb⟩ := (hQ.image hw).bddAbove
      exact ⟨b, fun a ha => hb (mem_image_of_mem _ ha)⟩
    have hwb (a : A) : w a ≤ max b 0 := by
      by_cases ha : a ∈ Q
      · show Q.indicator (wη : A → ℝ) a ≤ _
        rw [indicator_of_mem ha]
        exact (hb a ha).trans (le_max_left _ _)
      · rw [show w a = 0 from indicator_of_notMem ha _]
        exact le_max_right _ _
    have hDom (s : Set A) (hs : MeasurableSet s) :
        (∫ p, ‖f₀ p‖ * s.indicator w (Φ p) ∂sourceOnQ) ≤ (c * D).toReal * βQ.real s := by
      let g := (s ∩ Q).indicator (1 : A → ℝ≥0∞)
      have hg : Measurable g := measurable_const.indicator (hs.inter hQo.measurableSet)
      let F₀ (p : Levi × (Upper × K)) := ‖f₀ p‖ * s.indicator w (Φ p)
      have hF₀ : AEStronglyMeasurable F₀ sourceOnQ := hf₀.norm.aestronglyMeasurable.mul
        (((hwm.indicator hs).comp hΦ).aestronglyMeasurable)
      have hNN (p : Levi × (Upper × K)) : 0 ≤ F₀ p :=
        mul_nonneg (norm_nonneg _) (indicator_nonneg (fun a _ => hw₀ a) (Φ p))
      have hPt : ∀ᵐ p ∂sourceOnQ, ENNReal.ofReal (F₀ p) ≤ c * (δ p * g (Φ p)) := by
        filter_upwards [ae_restrict_of_ae hReg] with p hp
        by_cases hps : Φ p ∈ s ∩ Q
        · have hbY := hB₀ p.1 (hBU p hps.2).1
          change ENNReal.ofReal (‖θ p.1‖ * s.indicator w (Φ p)) ≤ _
          rw [indicator_of_mem hps.1, show w (Φ p) = wη (Φ p) from indicator_of_mem hps.2 _,
            hWeight p hp, ← mul_assoc (‖θ p.1‖), show g (Φ p) = 1 from indicator_of_mem hps 1, mul_one]
          calc
            _ ≤ ENNReal.ofReal (max B₀ 0 * (δ p).toReal) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (hbY.trans (le_max_left _ _)) ENNReal.toReal_nonneg)
            _ = c * δ p := by
              rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal (show δ p ≠ ∞ from absE_ne_top _)]
        · have hZero : s.indicator w (Φ p) = 0 := by
            by_cases hS : Φ p ∈ s
            · rw [indicator_of_mem hS]
              exact indicator_of_notMem (fun hQ' => hps ⟨hS,hQ'⟩) _
            · exact indicator_of_notMem hS w
          simp [F₀,hZero]
      have hInt : (∫⁻ p, ENNReal.ofReal (F₀ p) ∂sourceOnQ) ≤ (c * D) * βQ s := by
        calc
          _ ≤ ∫⁻ p, c * (δ p * g (Φ p)) ∂sourceOnQ := lintegral_mono_ae hPt
          _ ≤ ∫⁻ p, c * (δ p * g (Φ p)) ∂sourceMeasure := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = c * ∫⁻ p, δ p * g (Φ p) ∂sourceMeasure := lintegral_const_mul _ (hδ.mul (hg.comp hΦ))
          _ ≤ c * (D * ∫⁻ a, g a ∂β) := by gcongr; exact hVolume g hg
          _ = (c * D) * βQ s := by
            rw [show (∫⁻ a, g a ∂β) = β (s ∩ Q) from lintegral_indicator_one (hs.inter hQo.measurableSet),
              mul_assoc, show βQ s = β (s ∩ Q) from Measure.restrict_apply hs]
      have hFin : (c * D) * βQ s ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)
        (measure_lt_top βQ s).ne
      calc
        (∫ p, F₀ p ∂sourceOnQ) = (∫⁻ p, ENNReal.ofReal (F₀ p) ∂sourceOnQ).toReal :=
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hNN) hF₀
        _ ≤ ((c * D) * βQ s).toReal := ENNReal.toReal_mono hFin hInt
        _ = (c * D).toReal * βQ.real s := ENNReal.toReal_mul
    obtain ⟨rQ,hrQ,hRQ,hQBound⟩ := Distribution.boundedWeightedPushforward sourceOnQ βQ Φ f₀ w
      (c * D).toReal hΦ hACOnQ hf₀ hwm hw₀ ⟨max b 0,hwb⟩ hDom
    have hEq : rQ =ᵐ[βQ] r := by
      have hTest (T₀ : Set A) (hTc : IsCompact T₀) (hTo : IsClopen T₀) :
          (∫ a in T₀, rQ a ∂βQ) = ∫ a in T₀, r a ∂βQ := by
        let g : SchwartzBruhat A := Hecke.TestFunction.characteristic hTo hTc
        let gQ : SchwartzBruhat A := Hecke.TestFunction.characteristic (hTo.inter hQc) (hTc.inter_right hQc.1)
        have hg (a : A) : g a = T₀.indicator 1 a := rfl
        have hgQ (a : A) : gQ a = (T₀ ∩ Q).indicator 1 a := rfl
        have hLeft : (∫ a in T₀, rQ a ∂βQ) = ∫ a, rQ a * g a ∂βQ := by
          rw [← integral_indicator hTo.2.measurableSet]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro a
          change T₀.indicator rQ a = rQ a * g a
          rw [hg]
          by_cases ha : a ∈ T₀ <;> simp [ha]
        have hRight : (∫ a in T₀, r a ∂βQ) = ∫ a, r a * gQ a ∂β := by
          rw [show βQ = β.restrict Q from rfl, Measure.restrict_restrict hTo.2.measurableSet,
            ← integral_indicator (hTo.inter hQc).2.measurableSet]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro a
          change (T₀ ∩ Q).indicator r a = r a * gQ a
          rw [hgQ]
          by_cases ha : a ∈ T₀ ∩ Q <;> simp [ha]
        rw [hLeft, hRight, hRQ g g.continuous.measurable
          (g.continuous.bounded_above_of_compact_support g.hasCompactSupport), hPair gQ]
        let k (p : Levi × (Upper × K)) := f₀ p * g (Φ p)
        refine (integral_indicator (f := k) (μ := sourceMeasure) (hΦ hQo.measurableSet)).symm.trans ?_
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        change (Φ ⁻¹' Q).indicator k p = θ p.1 * gQ (Φ p)
        rw [hgQ]
        by_cases hp : Φ p ∈ Q
        · rw [indicator_of_mem (show p ∈ Φ ⁻¹' Q from hp)]
          change θ p.1 * g (Φ p) = _
          rw [hg]
          by_cases ht : Φ p ∈ T₀ <;> simp [hp,ht]
        · rw [indicator_of_notMem (show p ∉ Φ ⁻¹' Q from hp)]
          simp [hp]
      apply Distribution.ae_eq_of_setIntegral_compactClopen hrQ (hr.integrableOn_isCompact hQ)
      · simpa only [βQ, Measure.restrict_restrict hQo.measurableSet, inter_self] using hTest Q hQ hQc
      · exact hTest
    have hWQ : ∀ᵐ a ∂βQ, w a = wη a :=
      (ae_restrict_mem hQo.measurableSet).mono fun a ha => indicator_of_mem ha _
    refine ⟨(c * D).toReal, ae_mono (Measure.restrict_mono hLQ le_rfl) ?_⟩
    filter_upwards [hQBound,hEq,hWQ] with a ha hb hc
    rwa [hb,hc] at ha
  obtain ⟨r',heq,hbound⟩ := Distribution.exists_weightedDensityRepresentative β wη r hEach
  refine ⟨r',hr.congr heq.symm,fun f => ?_,hbound⟩
  refine Eq.trans ?_ (hR f)
  apply integral_congr_ae
  filter_upwards [heq] with y hy
  rw [hy]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
