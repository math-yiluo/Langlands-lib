import Langlands.Global.CompactQuotientFiniteLevelOrbits
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # The real quotient of a finite-level slice in `L²` -/

noncomputable section

open Function MeasureTheory Set Topology

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
  [IsTopologicalGroup G] [IsTopologicalGroup A]
  (Γ : Subgroup (G × A)) (K : OpenSubgroup A) (b : A)

set_option hygiene false in
local notation "X" => LeftCosetSpace Γ
set_option hygiene false in
local notation "S" => finiteLevelSlice Γ K b
set_option hygiene false in
local notation "Y" => LeftCosetSpace (finiteLevelRealSubgroup Γ K b)
set_option hygiene false in
local notation "π" => finiteLevelProjection Γ K b

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
theorem rightTranslate_mem_finiteLevelSlice_iff (a : G × K) (q : X) :
    rightTranslate Γ (a.1, (a.2 : A)) q ∈ S ↔ q ∈ S := by
  constructor
  · intro h
    have h' := (finiteLevelTranslate Γ K b a⁻¹ ⟨_, h⟩).property
    change rightTranslate Γ (a.1⁻¹, (a.2 : A)⁻¹)
      (rightTranslate Γ (a.1, (a.2 : A)) q) ∈ S at h'
    rwa [rightTranslate_mul, ← Prod.inv_mk, mul_inv_cancel, rightTranslate_one] at h'
  · intro h
    exact (finiteLevelTranslate Γ K b a ⟨q, h⟩).property

variable [MeasurableSpace X] [BorelSpace X]

private theorem measurableSet_finiteLevelSlice : MeasurableSet S :=
  (isClopen_finiteLevelSlice Γ K b).2.measurableSet

variable (μ : Measure X)

/-- The ambient measure restricted to the slice and regarded as a measure on the subtype. -/
def finiteLevelSliceMeasure : Measure S :=
  μ.comap Subtype.val

set_option hygiene false in
local notation "μS" => finiteLevelSliceMeasure Γ K b μ

theorem finiteLevelSliceMeasure_apply (s : Set S) :
    μS s = μ (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_finiteLevelSlice Γ K b)).comap_apply μ s

instance [IsFiniteMeasure μ] : IsFiniteMeasure μS :=
  ⟨by rw [finiteLevelSliceMeasure_apply, Set.image_univ, Subtype.range_coe]
      exact measure_lt_top μ S⟩

theorem finiteLevelTranslate_measurePreserving (a : G × K)
    (ha : MeasurePreserving (rightTranslate Γ (a.1, (a.2 : A))) μ μ) :
    MeasurePreserving (finiteLevelTranslate Γ K b a) μS μS := by
  let R := rightTranslate Γ (a.1, (a.2 : A))
  let r := finiteLevelTranslate Γ K b a
  have hr : Measurable r := ((continuous_finiteLevelTranslate Γ K b).comp
    (continuous_const.prodMk continuous_id)).measurable
  have hs := measurableSet_finiteLevelSlice Γ K b
  have hcoe := MeasurableEmbedding.subtype_coe hs
  have hpre : R ⁻¹' S = S := Set.ext (rightTranslate_mem_finiteLevelSlice_iff Γ K b a)
  refine ⟨hr, hcoe.map_injective ?_⟩
  change ((μS).map r).map Subtype.val = (μS).map Subtype.val
  rw [Measure.map_map hcoe.measurable hr]
  change (μS).map (R ∘ Subtype.val) = (μS).map Subtype.val
  rw [← Measure.map_map ha.measurable hcoe.measurable]
  simp only [finiteLevelSliceMeasure, map_comap_subtype_coe hs]
  calc
    (μ.restrict S).map R = (μ.restrict (R ⁻¹' S)).map R := by rw [hpre]
    _ = (μ.map R).restrict S :=
      ((rightTranslateHomeomorph Γ (a.1, (a.2 : A))).measurableEmbedding.restrict_map μ S).symm
    _ = μ.restrict S := by rw [ha.map_eq]

section RealMeasure

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The real quotient carries the pushforward of the slice measure. -/
def finiteLevelRealMeasure : Measure Y :=
  (μS).map π

instance [IsFiniteMeasure μ] : IsFiniteMeasure (finiteLevelRealMeasure Γ K b μ) :=
  Measure.isFiniteMeasure_map μS π

theorem finiteLevelProjection_measurePreserving :
    MeasurePreserving π μS (finiteLevelRealMeasure Γ K b μ) :=
  ⟨(finiteLevelProjection_isOpenQuotientMap Γ K b).continuous.measurable, rfl⟩

theorem finiteLevelRealMeasure_rightTranslate (a : G × K)
    (ha : MeasurePreserving (rightTranslate Γ (a.1, (a.2 : A))) μ μ) :
    MeasurePreserving (rightTranslate (finiteLevelRealSubgroup Γ K b) a.1)
      (finiteLevelRealMeasure Γ K b μ) (finiteLevelRealMeasure Γ K b μ) := by
  let T := rightTranslate (finiteLevelRealSubgroup Γ K b) a.1
  have hT : Measurable T := (continuous_rightTranslate _ _).measurable
  have hπ := (finiteLevelProjection_measurePreserving Γ K b μ).measurable
  have hr := finiteLevelTranslate_measurePreserving Γ K b μ a ha
  refine ⟨hT, ?_⟩
  change ((μS).map π).map T = (μS).map π
  rw [Measure.map_map hT hπ,
    show T ∘ π = π ∘ finiteLevelTranslate Γ K b a from
      funext (fun q => (finiteLevelProjection_translate Γ K b a q).symm),
    ← Measure.map_map hπ hr.measurable, hr.map_eq]

end RealMeasure

section Extension

/-- Extend a function on a slice by zero on the ambient quotient. -/
def finiteLevelZeroExtend (f : S → ℂ) (q : X) : ℂ := by
  classical
  exact if h : q ∈ S then f ⟨q, h⟩ else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A]
  [MeasurableSpace X] [BorelSpace X] in
@[simp]
theorem finiteLevelZeroExtend_coe (f : S → ℂ) (q : S) :
    finiteLevelZeroExtend Γ K b f q = f q :=
  dite_eq_left q.property

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A]
  [MeasurableSpace X] [BorelSpace X] in
theorem finiteLevelZeroExtend_of_not_mem (f : S → ℂ) {q : X} (hq : q ∉ S) :
    finiteLevelZeroExtend Γ K b f q = 0 :=
  dite_eq_right hq

theorem finiteLevelZeroExtend_ae_eq {f g : S → ℂ} (h : f =ᵐ[μS] g) :
    finiteLevelZeroExtend Γ K b f =ᵐ[μ] finiteLevelZeroExtend Γ K b g := by
  have hs := measurableSet_finiteLevelSlice Γ K b
  have h' : finiteLevelZeroExtend Γ K b f =ᵐ[μ.restrict S] finiteLevelZeroExtend Γ K b g :=
    (ae_restrict_iff_subtype hs).mpr (by
      change ∀ᵐ (x : S) ∂μS, finiteLevelZeroExtend Γ K b f x = finiteLevelZeroExtend Γ K b g x
      filter_upwards [h] with x hx
      simpa only [finiteLevelZeroExtend_coe] using hx)
  filter_upwards [(ae_restrict_iff' hs).mp h'] with q hq
  by_cases hmem : q ∈ S
  · exact hq hmem
  · simp only [finiteLevelZeroExtend_of_not_mem Γ K b _ hmem]

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A]
  [MeasurableSpace X] [BorelSpace X] in
private theorem indicator_finiteLevelZeroExtend (f : S → ℂ) :
    (S).indicator (finiteLevelZeroExtend Γ K b f) = finiteLevelZeroExtend Γ K b f := by
  funext q
  by_cases hq : q ∈ S
  · exact Set.indicator_of_mem hq _
  · rw [Set.indicator_of_notMem hq, finiteLevelZeroExtend_of_not_mem Γ K b _ hq]

private theorem memLp_finiteLevelZeroExtend {f : S → ℂ} (hf : MemLp f 2 μS) :
    MemLp (finiteLevelZeroExtend Γ K b f) 2 μ := by
  have hs := measurableSet_finiteLevelSlice Γ K b
  rw [← indicator_finiteLevelZeroExtend Γ K b f, memLp_indicator_iff_restrict hs.nullMeasurableSet,
    ← map_comap_subtype_coe hs]
  apply (MeasurableEmbedding.subtype_coe hs).memLp_map_measure_iff.mpr
  simpa only [Function.comp_def, finiteLevelZeroExtend_coe, finiteLevelSliceMeasure] using hf

private theorem eLpNorm_finiteLevelZeroExtend (f : S → ℂ) :
    eLpNorm (finiteLevelZeroExtend Γ K b f) 2 μ = eLpNorm f 2 μS := by
  have hs := measurableSet_finiteLevelSlice Γ K b
  rw [← indicator_finiteLevelZeroExtend Γ K b f,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, ← map_comap_subtype_coe hs,
    (MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure]
  simp only [Function.comp_def, finiteLevelZeroExtend_coe, finiteLevelSliceMeasure]

/-- Extension by zero embeds the slice `L²` isometrically in the ambient `L²`. -/
def finiteLevelL2Extend : Lp ℂ 2 μS →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let hLp (f : Lp ℂ 2 μS) := memLp_finiteLevelZeroExtend Γ K b μ (Lp.memLp f)
  refine {
    toLinearMap := { toFun := fun f => (hLp f).toLp _, map_add' := ?_, map_smul' := ?_ }
    norm_map' := ?_ }
  · intro f g
    apply Lp.ext
    filter_upwards [(hLp (f + g)).coeFn_toLp, (hLp f).coeFn_toLp, (hLp g).coeFn_toLp,
      finiteLevelZeroExtend_ae_eq Γ K b μ (Lp.coeFn_add f g),
      Lp.coeFn_add ((hLp f).toLp _) ((hLp g).toLp _)] with q hfg hf hg hadd hsum
    simp only [Pi.add_apply] at hsum
    rw [hsum, hfg, hadd, hf, hg]
    by_cases hq : q ∈ S <;> simp [finiteLevelZeroExtend, hq]
  · intro c f
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(hLp (c • f)).coeFn_toLp, (hLp f).coeFn_toLp,
      finiteLevelZeroExtend_ae_eq Γ K b μ (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((hLp f).toLp _)] with q hcf hf hsmul hmul
    simp only [Pi.smul_apply] at hmul
    rw [hmul, hcf, hsmul, hf]
    by_cases hq : q ∈ S <;> simp [finiteLevelZeroExtend, hq]
  · intro f
    change ‖(hLp f).toLp _‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hLp f).coeFn_toLp,
      eLpNorm_finiteLevelZeroExtend]

theorem coeFn_finiteLevelL2Extend (f : Lp ℂ 2 μS) :
    (finiteLevelL2Extend Γ K b μ f : X → ℂ) =ᵐ[μ] finiteLevelZeroExtend Γ K b f :=
  (memLp_finiteLevelZeroExtend Γ K b μ (Lp.memLp f)).coeFn_toLp

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A]
  [MeasurableSpace X] [BorelSpace X] in
private theorem finiteLevelZeroExtend_translate (a : G × K) (f : S → ℂ) :
    finiteLevelZeroExtend Γ K b f ∘ rightTranslate Γ (a.1, (a.2 : A)) =
      finiteLevelZeroExtend Γ K b (f ∘ finiteLevelTranslate Γ K b a) := by
  funext q
  by_cases hq : q ∈ S
  · let s : S := ⟨q, hq⟩
    change finiteLevelZeroExtend Γ K b f (finiteLevelTranslate Γ K b a s).val =
      finiteLevelZeroExtend Γ K b (f ∘ finiteLevelTranslate Γ K b a) s.val
    simp only [finiteLevelZeroExtend_coe, Function.comp_apply]
  · have hq' := fun h =>
      hq ((rightTranslate_mem_finiteLevelSlice_iff Γ K b a q).mp h)
    simp only [Function.comp_apply, finiteLevelZeroExtend_of_not_mem Γ K b _ hq,
      finiteLevelZeroExtend_of_not_mem Γ K b _ hq']

theorem finiteLevelL2Extend_translate (a : G × K)
    (ha : MeasurePreserving (rightTranslate Γ (a.1, (a.2 : A))) μ μ)
    (f : Lp ℂ 2 μS) :
    Lp.compMeasurePreserving _ ha (finiteLevelL2Extend Γ K b μ f) =
      finiteLevelL2Extend Γ K b μ (Lp.compMeasurePreserving _
        (finiteLevelTranslate_measurePreserving Γ K b μ a ha) f) := by
  let f' := Lp.compMeasurePreserving _ (finiteLevelTranslate_measurePreserving Γ K b μ a ha) f
  have hf' : (f' : S → ℂ) =ᵐ[μS] f ∘ finiteLevelTranslate Γ K b a :=
    Lp.coeFn_compMeasurePreserving f _
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (finiteLevelL2Extend Γ K b μ f) ha,
    ha.quasiMeasurePreserving.ae_eq_comp (coeFn_finiteLevelL2Extend Γ K b μ f),
    coeFn_finiteLevelL2Extend Γ K b μ f', finiteLevelZeroExtend_ae_eq Γ K b μ hf']
    with q h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrFun (finiteLevelZeroExtend_translate Γ K b a f) q).trans
    (h₃.trans h₄).symm))

end Extension

variable [MeasurableSpace Y] [BorelSpace Y]

set_option hygiene false in
local notation "ν" => finiteLevelRealMeasure Γ K b μ

/-- Pull back real-quotient `L²` to the slice, then extend by zero. -/
def finiteLevelL2Pullback : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (finiteLevelL2Extend Γ K b μ).comp
    (Lp.compMeasurePreservingₗᵢ ℂ π (finiteLevelProjection_measurePreserving Γ K b μ))

theorem coeFn_finiteLevelL2Pullback (f : Lp ℂ 2 ν) :
    (finiteLevelL2Pullback Γ K b μ f : X → ℂ) =ᵐ[μ]
      finiteLevelZeroExtend Γ K b (f ∘ π) :=
  (coeFn_finiteLevelL2Extend Γ K b μ _).trans
    (finiteLevelZeroExtend_ae_eq Γ K b μ
      (Lp.coeFn_compMeasurePreserving f (finiteLevelProjection_measurePreserving Γ K b μ)))

/-- The pullback intertwines right translate pullback on both `L²` spaces. -/
theorem finiteLevelL2Pullback_translate (a : G × K)
    (ha : MeasurePreserving (rightTranslate Γ (a.1, (a.2 : A))) μ μ)
    (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving _ ha (finiteLevelL2Pullback Γ K b μ f) =
      finiteLevelL2Pullback Γ K b μ (Lp.compMeasurePreserving _
        (finiteLevelRealMeasure_rightTranslate Γ K b μ a ha) f) := by
  have hπ := finiteLevelProjection_measurePreserving Γ K b μ
  have hr := finiteLevelTranslate_measurePreserving Γ K b μ a ha
  have hT := finiteLevelRealMeasure_rightTranslate Γ K b μ a ha
  change Lp.compMeasurePreserving _ ha (finiteLevelL2Extend Γ K b μ
    (Lp.compMeasurePreserving π hπ f)) = finiteLevelL2Extend Γ K b μ
      (Lp.compMeasurePreserving π hπ (Lp.compMeasurePreserving _ hT f))
  rw [finiteLevelL2Extend_translate]
  apply congrArg (finiteLevelL2Extend Γ K b μ)
  rw [← Lp.compMeasurePreserving_comp_apply f hπ hr,
    ← Lp.compMeasurePreserving_comp_apply f hT hπ]
  congr 2
  exact funext (finiteLevelProjection_translate Γ K b a)

end Langlands.Global.LeftCosetSpace
