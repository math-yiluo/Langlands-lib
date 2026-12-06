import Langlands.Global.CompactQuotientFiniteLevelL2
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The right level-fixed part of slice `L²` -/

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

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

set_option hygiene false in
local notation "μS" => finiteLevelSliceMeasure Γ K b μ
set_option hygiene false in
local notation "ν" => finiteLevelRealMeasure Γ K b μ

section Restriction

private theorem ae_finiteLevelSlice_of_ae {p : X → Prop} (hp : ∀ᵐ q ∂μ, p q) :
    ∀ᵐ q : S ∂μS, p q :=
  (ae_restrict_iff_subtype (isClopen_finiteLevelSlice Γ K b).2.measurableSet).mp
    (ae_restrict_of_ae hp)

private theorem memLp_finiteLevelRestrict (f : Lp ℂ 2 μ) :
    MemLp (fun q : S => f q) 2 μS := by
  have hs := (isClopen_finiteLevelSlice Γ K b).2.measurableSet
  have hcoe : MeasurePreserving ((↑) : S → X) μS (μ.restrict S) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hs μ⟩
  exact ((Lp.memLp f).restrict S).comp_measurePreserving hcoe

/-- Restriction to one slice is a contraction on `L²`. -/
def finiteLevelL2Restrict : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μS := by
  let hLp := memLp_finiteLevelRestrict Γ K b μ
  let R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μS := {
    toFun := fun f => (hLp f).toLp _
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(hLp (f + g)).coeFn_toLp, (hLp f).coeFn_toLp, (hLp g).coeFn_toLp,
        ae_finiteLevelSlice_of_ae Γ K b μ (Lp.coeFn_add f g),
        Lp.coeFn_add ((hLp f).toLp _) ((hLp g).toLp _)] with q hfg hf hg hadd hsum
      simp only [Pi.add_apply] at *
      rw [hsum, hf, hg, hfg]
      exact hadd
    map_smul' := by
      intro c f
      simp only [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [(hLp (c • f)).coeFn_toLp, (hLp f).coeFn_toLp,
        ae_finiteLevelSlice_of_ae Γ K b μ (Lp.coeFn_smul c f),
        Lp.coeFn_smul c ((hLp f).toLp _)] with q hcf hf hsmul hmul
      simp only [Pi.smul_apply] at *
      rw [hmul, hf, hcf]
      exact hsmul }
  refine R.mkContinuous 1 (fun f => ?_)
  have hs := (isClopen_finiteLevelSlice Γ K b).2.measurableSet
  have hcoe := MeasurableEmbedding.subtype_coe hs
  change ‖(hLp f).toLp _‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hLp f).coeFn_toLp]
  change (eLpNorm (f ∘ Subtype.val) 2 (μ.comap Subtype.val)).toReal ≤ _
  rw [← hcoe.eLpNorm_map_measure, map_comap_subtype_coe hs]
  have hf : eLpNorm f 2 μ < ⊤ := (Lp.memLp f).eLpNorm_lt_top
  exact ENNReal.toReal_mono (ne_of_lt hf) (eLpNorm_restrict_le f 2 μ S)

theorem coeFn_finiteLevelL2Restrict (f : Lp ℂ 2 μ) :
    (finiteLevelL2Restrict Γ K b μ f : S → ℂ) =ᵐ[μS] fun q => f q :=
  (memLp_finiteLevelRestrict Γ K b μ f).coeFn_toLp

theorem finiteLevelL2Restrict_translate (a : G × K)
    (ha : MeasurePreserving (rightTranslate Γ (a.1, (a.2 : A))) μ μ) (f : Lp ℂ 2 μ) :
    finiteLevelL2Restrict Γ K b μ (Lp.compMeasurePreserving _ ha f) =
      Lp.compMeasurePreserving _ (finiteLevelTranslate_measurePreserving Γ K b μ a ha)
        (finiteLevelL2Restrict Γ K b μ f) := by
  let r := finiteLevelTranslate Γ K b a
  let hr := finiteLevelTranslate_measurePreserving Γ K b μ a ha
  let R := finiteLevelL2Restrict Γ K b μ
  let f' := Lp.compMeasurePreserving _ ha f
  apply Lp.ext
  filter_upwards [coeFn_finiteLevelL2Restrict Γ K b μ f',
    ae_finiteLevelSlice_of_ae Γ K b μ (Lp.coeFn_compMeasurePreserving f ha),
    Lp.coeFn_compMeasurePreserving (R f) hr,
    hr.quasiMeasurePreserving.ae_eq_comp (coeFn_finiteLevelL2Restrict Γ K b μ f)]
    with q h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((h₃.trans h₄).symm))

theorem finiteLevelL2Extend_restrict_of_supported (f : Lp ℂ 2 μ)
    (hf : ∀ᵐ q ∂μ.restrict (S)ᶜ, f q = 0) :
    finiteLevelL2Extend Γ K b μ (finiteLevelL2Restrict Γ K b μ f) = f := by
  let R := finiteLevelL2Restrict Γ K b μ
  have hs := (isClopen_finiteLevelSlice Γ K b).2.measurableSet
  apply Lp.ext
  filter_upwards [coeFn_finiteLevelL2Extend Γ K b μ (R f),
    finiteLevelZeroExtend_ae_eq Γ K b μ (coeFn_finiteLevelL2Restrict Γ K b μ f),
    (ae_restrict_iff' hs.compl).mp hf] with q h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hq : q ∈ S
  · exact finiteLevelZeroExtend_coe Γ K b (fun x : S => f x) ⟨q, hq⟩
  · rw [finiteLevelZeroExtend_of_not_mem Γ K b _ hq, h₃ hq]

end Restriction

section Averaging

variable [CompactSpace X] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (κ : Measure K) [IsProbabilityMeasure κ]

private local instance : CompactSpace S :=
  isCompact_iff_compactSpace.mp (isClopen_finiteLevelSlice Γ K b).1.isCompact

private local instance : CompactSpace Y :=
  compactSpace_finiteLevelRealQuotient Γ K b

/-- The orbit of a continuous function under right translation by the level. -/
private def finiteLevelContinuousOrbit (f : C(S, ℂ)) : C(K, C(S, ℂ)) :=
  (⟨fun p : K × S => f (finiteLevelTranslate Γ K b (1, p.1) p.2), f.continuous.comp
    ((continuous_finiteLevelTranslate Γ K b).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩ :
      C(K × S, ℂ)).curry

omit [MeasurableSpace X] [BorelSpace X] in
private theorem integrable_finiteLevelContinuousOrbit (f : C(S, ℂ)) :
    Integrable (finiteLevelContinuousOrbit Γ K b f) κ :=
  (finiteLevelContinuousOrbit Γ K b f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem finiteLevelAverage_invariant [MeasurableMul K] [κ.IsMulLeftInvariant] (f : C(S, ℂ))
    (k : K) (q : S) :
    (∫ j, finiteLevelContinuousOrbit Γ K b f j ∂κ) (finiteLevelTranslate Γ K b (1, k) q) =
      (∫ j, finiteLevelContinuousOrbit Γ K b f j ∂κ) q := by
  rw [ContinuousMap.integral_apply (integrable_finiteLevelContinuousOrbit Γ K b κ f),
    ContinuousMap.integral_apply (integrable_finiteLevelContinuousOrbit Γ K b κ f)]
  change (∫ j : K, f (finiteLevelTranslate Γ K b (1, j)
      (finiteLevelTranslate Γ K b (1, k) q)) ∂κ) = _
  simp only [finiteLevelTranslate_mul, Prod.mk_mul_mk, one_mul]
  exact integral_mul_left_eq_self (fun j : K => f (finiteLevelTranslate Γ K b (1, j) q)) k

variable [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure μ]

set_option hygiene false in
local notation "J" =>
  Lp.compMeasurePreservingₗᵢ ℂ π (finiteLevelProjection_measurePreserving Γ K b μ)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private theorem finiteLevelContinuousPullback_toLp (f : C(Y, ℂ)) :
    J (ContinuousMap.toLp 2 ν ℂ f) =
      ContinuousMap.toLp 2 μS ℂ
        (f.comp ⟨π, (finiteLevelProjection_isOpenQuotientMap Γ K b).continuous⟩) := by
  let hπ := finiteLevelProjection_measurePreserving Γ K b μ
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 ν ℂ f) hπ,
    hπ.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μS
      (f.comp ⟨π, (finiteLevelProjection_isOpenQuotientMap Γ K b).continuous⟩)]
    with q h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Y] [BorelSpace Y] in
private theorem finiteLevelContinuousOrbit_toLp (f : C(S, ℂ)) (k : K)
    (hk : MeasurePreserving (finiteLevelTranslate Γ K b (1, k)) μS μS) :
    ContinuousMap.toLp 2 μS ℂ (finiteLevelContinuousOrbit Γ K b f k) =
      Lp.compMeasurePreserving _ hk (ContinuousMap.toLp 2 μS ℂ f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μS
      (finiteLevelContinuousOrbit Γ K b f k),
    Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μS ℂ f) hk,
    hk.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μS f)]
      with q h₁ h₂ h₃
  exact h₁.trans ((h₂.trans h₃).symm)

variable [T2Space X] [μ.Regular] [MeasurableMul K] [κ.IsMulLeftInvariant]

private local instance : (μS).Regular :=
  Measure.Regular.comap' μ (isClopen_finiteLevelSlice Γ K b).2.isOpenEmbedding_subtypeVal

include κ in
/-- On the slice, every level-fixed `L²` class is pulled back from the real quotient. -/
theorem mem_range_finiteLevelSlicePullback_of_fixed (f : Lp ℂ 2 μS)
    (hK : ∀ k : K, MeasurePreserving (finiteLevelTranslate Γ K b (1, k)) μS μS)
    (hf : ∀ k : K, Lp.compMeasurePreserving _ (hK k) f = f) :
    f ∈ Set.range J := by
  have hdense := ContinuousMap.toLp_denseRange (p := 2) (E := ℂ) (𝕜 := ℂ) μS ENNReal.ofNat_ne_top
  let pullback : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μS := J
  have hclosed : IsClosed (Set.range pullback) := pullback.isometry.isClosedEmbedding.isClosed_range
  change f ∈ Set.range pullback
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hdense f ε hε
  let a : C(S, ℂ) := ∫ k, finiteLevelContinuousOrbit Γ K b g k ∂κ
  let T : C(S, ℂ) →L[ℂ] Lp ℂ 2 μS := ContinuousMap.toLp 2 μS ℂ
  have hInt := integrable_finiteLevelContinuousOrbit Γ K b κ g
  obtain ⟨F, hF⟩ := exists_continuous_finiteLevelDescend Γ K b a
    (finiteLevelAverage_invariant Γ K b κ g)
  have hFa : F.comp ⟨π, (finiteLevelProjection_isOpenQuotientMap Γ K b).continuous⟩ = a :=
    ContinuousMap.ext hF
  refine ⟨T a, ⟨ContinuousMap.toLp 2 ν ℂ F, ?_⟩, ?_⟩
  · rw [finiteLevelContinuousPullback_toLp, hFa]
  · have hLpInt : Integrable (fun k : K => T (finiteLevelContinuousOrbit Γ K b g k)) κ :=
      T.integrable_comp hInt
    have hmean : T a = ∫ k, T (finiteLevelContinuousOrbit Γ K b g k) ∂κ :=
      (T.integral_comp_comm hInt).symm
    have hnorm :
        ‖T a - f‖ ≤ ‖T g - f‖ := by
      have hconst : (∫ _ : K, f ∂κ) = f := by
        simpa only [probReal_univ, one_smul] using (integral_const (μ := κ) f)
      have hresidual : (∫ k, (T (finiteLevelContinuousOrbit Γ K b g k) - f) ∂κ) = T a - f := by
        rw [integral_sub hLpInt (integrable_const f), hconst, ← hmean]
      rw [← hresidual]
      have h := norm_integral_le_of_norm_le_const
        (μ := κ) (C := ‖T g - f‖)
        (ae_of_all κ (fun k => show ‖T (finiteLevelContinuousOrbit Γ K b g k) - f‖ ≤ _ from by
          let U : Lp ℂ 2 μS →ₗᵢ[ℂ] Lp ℂ 2 μS := Lp.compMeasurePreservingₗᵢ ℂ _ (hK k)
          have hgk : T (finiteLevelContinuousOrbit Γ K b g k) = U (T g) :=
            finiteLevelContinuousOrbit_toLp Γ K b μ g k (hK k)
          have hfk : U f = f := hf k
          rw [hgk, ← U.norm_map (T g - f), map_sub, hfk]))
      simpa only [probReal_univ, mul_one] using h
    rw [dist_comm, dist_eq_norm]
    exact hnorm.trans_lt (by simpa only [dist_comm f, dist_eq_norm] using hg)

include κ in
/-- A level-fixed ambient `L²` class supported on a slice is in the image of the
real-quotient isometry. -/
theorem mem_range_finiteLevelL2Pullback_of_fixed (f : Lp ℂ 2 μ)
    (hK : ∀ k : K, MeasurePreserving (rightTranslate Γ (1, (k : A))) μ μ)
    (hf : ∀ k : K, Lp.compMeasurePreserving _ (hK k) f = f)
    (hs : ∀ᵐ q ∂μ.restrict (S)ᶜ, f q = 0) :
    f ∈ Set.range (finiteLevelL2Pullback Γ K b μ) := by
  let R := finiteLevelL2Restrict Γ K b μ
  have hKS (k : K) :=
    finiteLevelTranslate_measurePreserving Γ K b μ (1, k) (hK k)
  have hfS (k : K) : Lp.compMeasurePreserving _ (hKS k) (R f) = R f := by
    rw [← finiteLevelL2Restrict_translate Γ K b μ (1, k) (hK k), hf k]
  obtain ⟨F, hF⟩ :=
    mem_range_finiteLevelSlicePullback_of_fixed Γ K b μ κ (R f) hKS hfS
  refine ⟨F, ?_⟩
  change finiteLevelL2Extend Γ K b μ (J F) = f
  rw [hF]
  exact finiteLevelL2Extend_restrict_of_supported Γ K b μ f hs

end Averaging

end Langlands.Global.LeftCosetSpace
