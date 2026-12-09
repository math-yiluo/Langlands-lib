import Langlands.Covering.AdeleCovolumeDomain
import Langlands.Global.AdelicCoordinateExhaustion
import Langlands.Global.RankinSelberg.RectangleTateProof

/-! # The adelic Haar measure on the selected coordinates of a simple root -/

noncomputable section

open NumberField hiding FinitePlace InfinitePlace
open MeasureTheory Set
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal
open Langlands.LocalFactor.Archimedean
open scoped Classical ENNReal NNReal

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

attribute [local instance] completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact offMeasurableSpace offBorelSpace
  offSecondCountable offOpen

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- The covolume of the integer lattice for ordinary real and twice complex Lebesgue measure. -/
def kpSelectedPlaceCovolume (K : Type u) [Field K] [NumberField K] : ℝ :=
  (2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    ZLattice.covolume (mixedEmbedding.idealLattice K (integerIdeal K))

theorem kpSelectedPlaceCovolume_pos : 0 < kpSelectedPlaceCovolume K :=
  mul_pos (pow_pos (by norm_num) _) (ZLattice.covolume_pos _ _)

/-- The archimedean coordinates and the finite coordinates in `S` of one adele. -/
def kpSelectedPlaceCoordinates (S : Finset (FinitePlace K)) (a : Adeles K) :
    mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1) :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1, fun w => a.2 w.1)

/-- The product of ordinary real Lebesgue, twice complex Lebesgue and the
specified measures at the finite places of `S`. -/
def kpSelectedPlaceMeasure {S : Finset (FinitePlace K)}
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) :
    Measure (mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) :=
  ((Measure.pi fun _ => (volume : Measure ℝ)).prod
    (Measure.pi fun _ => complexStandardMeasure.measure)).prod (Measure.pi ν)

private theorem kpSelectedPlace_archVolume :
    (Measure.pi fun _ => (volume : Measure ℝ)).prod
      (Measure.pi fun _ => complexStandardMeasure.measure) (archDomain K) =
        ENNReal.ofReal (kpSelectedPlaceCovolume K) := by
  simpa [kpSelectedPlaceCovolume, Hecke.mixedGaussianConst, realSelfDualMeasure,
    complexSelfDualMeasure, realScaledMeasure, complexScaledMeasure, realStandardMeasure,
    NumberField.InfinitePlace.nrComplexPlaces] using
    (archVolume (F := K) (fun _ => (1 : ℝˣ)) (fun _ => (1 : ℂˣ)))

variable (S : Finset (FinitePlace K))

private def selectedSplit :
    Adeles K ≃ₜ+ (mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) ×
      OffAdeles K S where
  toFun a := (kpSelectedPlaceCoordinates S a, (split K S a.2).2)
  invFun p := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm p.1.1,
    (split K S).symm (p.1.2, p.2))
  left_inv a := Prod.ext (RingEquiv.symm_apply_apply _ _) (Homeomorph.symm_apply_apply _ _)
  right_inv p := by
    obtain ⟨⟨pArch, pS⟩, pOff⟩ := p
    have h := (split K S).apply_symm_apply (pS, pOff)
    apply Prod.ext (Prod.ext (RingEquiv.apply_symm_apply _ _) ?_)
    · change ((split K S) ((split K S).symm (pS, pOff))).2 = pOff
      exact congrArg Prod.snd h
    · change ((split K S) ((split K S).symm (pS, pOff))).1 = pS
      exact congrArg Prod.fst h
  map_add' a b := Prod.ext (Prod.ext (map_add _ _ _) rfl) rfl
  continuous_toFun := by
    apply Continuous.prodMk (Continuous.prodMk ((continuous_infiniteAdeleCoordinates K).comp
      continuous_fst) ?_) (continuous_snd.comp ((split K S).continuous.comp continuous_snd))
    exact continuous_pi fun w => (RestrictedProduct.continuous_eval w.1).comp continuous_snd
  continuous_invFun :=
    ((continuous_infiniteAdeleCoordinates_symm K).comp (continuous_fst.comp continuous_fst)).prodMk
      ((split K S).symm.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem measurable_kpSelectedPlaceCoordinates : Measurable (kpSelectedPlaceCoordinates S) :=
  (selectedSplit S).toHomeomorph.toMeasurableEquiv.measurable.fst

private def offIntegerCompacts : TopologicalSpace.PositiveCompacts (OffAdeles K S) where
  carrier := offIntegers K S
  isCompact' := isCompact_offIntegers K S
  interior_nonempty' := by
    rw [(isOpen_offIntegers K S).interior_eq]
    exact ⟨0, fun w => (w.1.adicCompletionIntegers K).zero_mem⟩

variable {S}

set_option maxHeartbeats 600000 in
private theorem map_selectedSplit_eq {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ)
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure]
    (hν : ∀ w, ν w (w.1.adicCompletionIntegers K) = 1) :
    μ.map (selectedSplit S) = (ENNReal.ofReal (kpSelectedPlaceCovolume K))⁻¹ •
      (kpSelectedPlaceMeasure ν).prod (Measure.addHaarMeasure (offIntegerCompacts S)) := by
  let e := selectedSplit S
  let ω := Measure.addHaarMeasure (offIntegerCompacts S)
  let Q := (kpSelectedPlaceMeasure ν).prod ω
  let B : Set (∀ w : S, FiniteCompletion K w.1) :=
    univ.pi fun w => (w.1.adicCompletionIntegers K : Set (FiniteCompletion K w.1))
  let T := (archDomain K ×ˢ B) ×ˢ offIntegers K S
  have he : Measurable e := e.toHomeomorph.measurable
  have hT : MeasurableSet T :=
    ((ZSpan.fundamentalDomain_measurableSet _).prod
      (MeasurableSet.univ_pi fun _ => (Valued.isOpen_valuationSubring _).measurableSet)).prod
      (isOpen_offIntegers K S).measurableSet
  have hpre : e ⁻¹' T = adeleDomain K := by
    ext a
    simp only [Set.mem_preimage, T, Set.mem_prod, B, Set.mem_univ_pi, offIntegers, Set.mem_ofPred_eq]
    change ((InfiniteAdeleRing.ringEquiv_mixedSpace K a.1 ∈ archDomain K ∧
      (∀ w : S, a.2 w.1 ∈ w.1.adicCompletionIntegers K)) ∧
      (∀ w : {w : FinitePlace K // w ∉ S}, a.2 w.1 ∈ w.1.adicCompletionIntegers K)) ↔
      a ∈ adeleDomain K
    exact ⟨fun h => ⟨h.1.1, fun w => if hw : w ∈ S then h.1.2 ⟨w, hw⟩
      else h.2 ⟨w, hw⟩⟩, fun h => ⟨⟨h.1, fun w => h.2 w.1⟩, fun w => h.2 w.1⟩⟩
  have hdom : MeasurableSet (adeleDomain K) := hpre ▸ he hT
  have hf : IsAddFundamentalDomain (principalAdeles K) (adeleDomain K) μ := by
    apply IsAddFundamentalDomain.mk' hdom.nullMeasurableSet
    intro a
    obtain ⟨γ, hγ⟩ := exists_add_mem_adeleDomain a
    refine ⟨⟨Langlands.Global.diagonal K γ, ⟨γ, rfl⟩⟩, hγ, ?_⟩
    rintro ⟨_, β, rfl⟩ hβ
    exact Subtype.ext (congrArg (Langlands.Global.diagonal K) (eq_of_add_mem_adeleDomain hβ hγ))
  have : Countable (principalAdeles K) := by
    let := numberField_countable K
    exact (Set.countable_range (Langlands.Global.diagonal K)).to_subtype
  have : μ.IsAddHaarMeasure := hμ.1
  have hmass : μ (adeleDomain K) = 1 :=
    (hf.measure_eq (isAddFundamentalDomain_adeleCovolumeDomain K μ)).trans
      (measure_adeleCovolumeDomain K hμ)
  have hω : ω (offIntegers K S) = 1 := Measure.addHaarMeasure_self
  have hQ : Q T = ENNReal.ofReal (kpSelectedPlaceCovolume K) := by
    dsimp only [Q, T, kpSelectedPlaceMeasure, B]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, hω, kpSelectedPlace_archVolume,
      Finset.prod_eq_one (fun w _ => hν w), mul_one, mul_one]
  have : LocallyCompactSpace (OffAdeles K S) :=
    (isCompact_offIntegers K S).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_offIntegers K S).mem_nhds (show (0 : OffAdeles K S) ∈ offIntegers K S from
        fun w => (w.1.adicCompletionIntegers K).zero_mem))
  have : ω.IsAddHaarMeasure := by unfold ω; infer_instance
  have : SigmaFinite ω := inferInstance
  let μR : {w : NumberField.InfinitePlace K // w.IsReal} → Measure ℝ := fun _ => volume
  let μC : {w : NumberField.InfinitePlace K // w.IsComplex} → Measure ℂ :=
    fun _ => complexStandardMeasure.measure
  have : ∀ w, (μC w).IsAddHaarMeasure := fun _ => complexStandardMeasure.isAddHaar
  have : ∀ w, SigmaFinite (μC w) := fun w => inferInstanceAs (SigmaFinite (μC w))
  have : (Measure.pi μR).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (Measure.pi μC).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : ((Measure.pi μR).prod (Measure.pi μC)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (kpSelectedPlaceMeasure ν).IsAddHaarMeasure := by
    change (((Measure.pi μR).prod (Measure.pi μC)).prod (Measure.pi ν)).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have : Q.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (μ.map e).IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map μ e.continuous e.symm.continuous
  let c := Measure.addHaarScalarFactor (μ.map e) Q
  have heq : μ.map e = (c : ℝ≥0∞) • Q :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℝ≥0∞) * ENNReal.ofReal (kpSelectedPlaceCovolume K) = 1 := by
    have h := congrArg (fun m => m T) heq
    rwa [Measure.map_apply he hT, hpre, hmass, Measure.smul_apply,
      smul_eq_mul, hQ, eq_comm] at h
  rw [show selectedSplit S = e from rfl, heq]
  congr 1
  have hb : 0 < ENNReal.ofReal (kpSelectedPlaceCovolume K) :=
    ENNReal.ofReal_pos.mpr kpSelectedPlaceCovolume_pos
  rw [← mul_one (c : ℝ≥0∞),
    ← ENNReal.mul_inv_cancel hb.ne' ENNReal.ofReal_ne_top, ← mul_assoc, hc, one_mul]

/-- For a singleton family of root entries, the image of the covolume-one measure
restricted to integral entries outside `S` is the selected product measure divided
by the standard archimedean covolume. -/
def KPSelectedPlaceHaarStatement (ι : Type v) [Unique ι] (μ : Measure (Adeles K))
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure] : Prop :=
  IsCovolumeOneAdeleHaar μ →
  (∀ w, ν w (w.1.adicCompletionIntegers K) = 1) →
  ((Measure.pi fun _ : ι => μ).restrict (AdelicCoordinateExhaustion.integralOutside ι S)).map
    (fun y => kpSelectedPlaceCoordinates S (y default)) =
  (ENNReal.ofReal (kpSelectedPlaceCovolume K))⁻¹ • kpSelectedPlaceMeasure ν

theorem kpMapSelectedPlaceHaar (ι : Type v) [Unique ι] (μ : Measure (Adeles K))
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure] :
    KPSelectedPlaceHaarStatement ι μ ν := by
  intro hμ hν
  let e := selectedSplit S
  have he : Measurable e := e.toHomeomorph.measurable
  have hmeas : Measurable (fun y : ι → Adeles K => kpSelectedPlaceCoordinates S (y default)) :=
    (measurable_kpSelectedPlaceCoordinates S).comp (measurable_pi_apply (default : ι))
  ext t ht
  let E := t ×ˢ offIntegers K S
  have hE : MeasurableSet E := ht.prod (isOpen_offIntegers K S).measurableSet
  have hset : (fun y : ι → Adeles K => kpSelectedPlaceCoordinates S (y default)) ⁻¹' t ∩
      AdelicCoordinateExhaustion.integralOutside ι S =
      (MeasurableEquiv.funUnique ι (Adeles K)) ⁻¹' (e ⁻¹' E) := by
    ext y
    change (_ ∈ t ∧ (∀ w ∉ S, ∀ i, (y i).2 w ∈ w.adicCompletionIntegers K)) ↔
      (_ ∈ t ∧ (∀ w : {w : FinitePlace K // w ∉ S}, (y default).2 w.1 ∈
        w.1.adicCompletionIntegers K))
    exact and_congr_right (fun _ => ⟨fun h w => h w.1 w.2 default, fun h w hw i => by
      rw [Unique.eq_default i]
      exact h ⟨w, hw⟩⟩)
  rw [Measure.map_apply hmeas ht, Measure.restrict_apply (hmeas ht), hset,
    (measurePreserving_funUnique μ ι).measure_preimage
      (he hE).nullMeasurableSet,
    ← Measure.map_apply he hE, map_selectedSplit_eq hμ ν hν]
  simp only [Measure.smul_apply, E, Measure.prod_prod]
  rw [show Measure.addHaarMeasure (offIntegerCompacts S) (offIntegers K S) = 1 from
    Measure.addHaarMeasure_self, mul_one]

/-- The selected-place integral of a measurable joint function, in the coordinates
of a single root entry. -/
theorem kpSetIntegralSelectedPlaceHaar {ι : Type v} [Unique ι] {μ : Measure (Adeles K)}
    (hμ : IsCovolumeOneAdeleHaar μ)
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure]
    (hν : ∀ w, ν w (w.1.adicCompletionIntegers K) = 1)
    {G : (mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) → ℂ}
    (hG : Measurable G) :
    (∫ y in AdelicCoordinateExhaustion.integralOutside ι S,
      G (kpSelectedPlaceCoordinates S (y default)) ∂(Measure.pi fun _ : ι => μ)) =
        ((kpSelectedPlaceCovolume K)⁻¹ : ℝ) *
          ∫ p, G p ∂kpSelectedPlaceMeasure ν := by
  have hmeas : Measurable (fun y : ι → Adeles K => kpSelectedPlaceCoordinates S (y default)) :=
    (measurable_kpSelectedPlaceCoordinates S).comp (measurable_pi_apply (default : ι))
  rw [← integral_map_of_stronglyMeasurable hmeas hG.stronglyMeasurable,
    kpMapSelectedPlaceHaar ι μ ν hμ hν, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal kpSelectedPlaceCovolume_pos.le, Complex.real_smul]

end Langlands.KazhdanPatterson
