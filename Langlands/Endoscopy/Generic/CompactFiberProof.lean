import Langlands.Endoscopy.Generic.CompactFiber

/-! # Compact images and weights by integration along the fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h

namespace CompactFiber
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} {θ : MulAut G} {ι : H →* G} {V : Set H} {δ : ℝ}
    {P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G}

omit [IsTopologicalGroup G] [BorelSpace G] in
private theorem pos (μ : Measure G) [μ.IsHaarMeasure] (J : OpenSubgroup G)
    (hc : IsCompact (J : Set G)) : (μ.real (J : Set G) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (J.isOpen.measure_pos μ ⟨1, J.one_mem⟩).ne' hc.measure_lt_top.ne).ne'

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup H] in
private theorem on_fiber (hf : TwistedFibers ν θ ι V δ P) (hi : ∀ m, θ (ι m) = ι m)
    {J : OpenSubgroup G} {K : OpenSubgroup H} (hv : (K : Set H) ⊆ V)
    (hJ : ∀ m, ι m ∈ J ↔ m ∈ K) (u : SchwartzBruhat G) (b : SchwartzBruhat H)
    (hu : Function.support u ⊆ (J : Set G))
    (y : G) (hy : ∃ g ∈ J, ∃ m ∈ K, g * ι m * (θ g)⁻¹ = y) (z : ℂ)
    (hz : ∀ g ∈ J, ∀ m ∈ K, g * ι m * (θ g)⁻¹ = y → u g * b m = z) :
    P u b y = (δ : ℂ)⁻¹ * ((ν.real (K : Set H) : ℂ) * z) := by
  obtain ⟨g, hg, m, hm, rfl⟩ := hy
  rw [(hf u b).2 g m (hv hm)]
  have h : (fun j : H => u (g * ι j) * b (j⁻¹ * m * j)) =
      (K : Set H).indicator (fun _ => z) := by
    funext j
    by_cases hj : j ∈ (K : Set H)
    · rw [Set.indicator_of_mem hj]
      apply hz _ (J.mul_mem hg ((hJ j).mpr hj)) _ (K.mul_mem (K.mul_mem (K.inv_mem hj) hm) hj)
      simp [mul_assoc, hi]
    · rw [Set.indicator_of_notMem hj]
      have hgj : g * ι j ∉ J := fun h => hj ((hJ j).mp ((J.toSubgroup.mul_mem_cancel_left hg).mp h))
      rw [not_ne_iff.mp (mt (@hu (g * ι j)) hgj), zero_mul]
  rw [h, integral_indicator_const _ K.isOpen.measurableSet, Complex.real_smul]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem support_indicator (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) :
    Function.support (subgroupIndicator J hJ) ⊆ (J : Set G) := by
  intro x hx
  exact by_contra fun h => hx (Set.indicator_of_notMem h _)

private theorem mass (μ : Measure G) (ν : Measure H) (hp : IsTwistedPush μ ν θ ι V P)
    {J : OpenSubgroup G} {K : OpenSubgroup H} (hv : (K : Set H) ⊆ V)
    (hJ : IsCompact (J : Set G)) (hK : IsCompact (K : Set H)) (k : SchwartzBruhat G)
    (hk : ∀ g ∈ J, ∀ m ∈ K, k (g * ι m * (θ g)⁻¹) = 1) :
    (∫ y, P (subgroupIndicator J hJ) (subgroupIndicator K hK) y * k y ∂μ) =
      (μ.real (J : Set G) : ℂ) * (ν.real (K : Set H) : ℂ) := by
  rw [hp, ← Complex.real_smul, ← integral_indicator_const _ J.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with g
  rw [subgroupIndicator_apply]
  by_cases hg : g ∈ (J : Set G)
  · rw [Set.indicator_of_mem hg, one_mul, Set.indicator_of_mem hg,
      ← mul_one (ν.real (K : Set H) : ℂ), ← Complex.real_smul,
      ← integral_indicator_const _ K.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards with m
    by_cases hm : m ∈ (K : Set H)
    · rw [Set.indicator_of_mem (hv hm), hk _ hg _ hm, mul_one, subgroupIndicator_apply]
    · rw [Set.indicator_of_notMem hm]
      by_cases hm' : m ∈ V
      · rw [Set.indicator_of_mem hm', subgroupIndicator_apply, Set.indicator_of_notMem hm, zero_mul]
      · rw [Set.indicator_of_notMem hm']
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]

end CompactFiber
open CompactFiber

set_option maxHeartbeats 800000 in
theorem compactFiber : CompactFiberStatement.{g,h} := by
  intro G _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ θ ι V δ P J C c a A hp hf hi hj hv hJ hvol hinc
  let Y : Set G := A ⁻¹' (C.K : Set G)
  let M : Set G := {y | ∃ g ∈ J, ∃ m ∈ c.K, g * ι m * (θ g)⁻¹ = y}
  have hsub : M ⊆ Y := by
    rintro y ⟨g, hg, m, hm, rfl⟩
    exact hinc _ hg _ hm
  have hsupport (u : SchwartzBruhat G) (b : SchwartzBruhat H)
      (hu : Function.support u ⊆ (J : Set G)) (hb : Function.support b ⊆ (c.K : Set H)) :
      Function.support (P u b) ⊆ M := by
    intro y hy
    obtain ⟨g, hg, m, hm, _, ht⟩ := (hf u b).1 y hy
    exact ⟨g, hu hg, m, hb hm, ht⟩
  have hn := pos μ J hj
  have hc := pos μ C.K C.compact
  have hm := pos ν c.K c.compact
  have he : (μ.real (C.K : Set G) : ℂ) = (δ : ℂ) * (μ.real (J : Set G) : ℂ) := by
    rw [hvol, Complex.ofReal_mul]
  have hd : (δ : ℂ) ≠ 0 := left_ne_zero_of_mul (he ▸ hc)
  have hfull : Y ⊆ M := by
    let u := subgroupIndicator J hj
    let b := subgroupIndicator c.K c.compact
    let k := pullback A (subgroupIndicator C.K C.compact)
    let W := Function.support (P u b)
    have hwm : W ⊆ M := hsupport _ _ (support_indicator _ _) (support_indicator _ _)
    have hw := hwm.trans hsub
    have hcl := isClopen_support (P u b)
    have hval : (fun y => P u b y * k y) =
        W.indicator (fun _ => (δ : ℂ)⁻¹ * (ν.real (c.K : Set H) : ℂ)) := by
      funext y
      by_cases hy : y ∈ W
      · have hy' : A y ∈ (C.K : Set G) := hw hy
        rw [Set.indicator_of_mem hy, show k y = 1 from Set.indicator_of_mem hy' _, mul_one,
          on_fiber hf hi hv hJ u b (support_indicator _ _) y (hwm hy) 1, mul_one]
        intro g hg m hmem _
        rw [show u g = 1 from Set.indicator_of_mem (show g ∈ (J : Set G) from hg) _,
          show b m = 1 from Set.indicator_of_mem (show m ∈ (c.K : Set H) from hmem) _, one_mul]
      · rw [Set.indicator_of_notMem hy, show P u b y = 0 from not_ne_iff.mp hy, zero_mul]
    have hmass := mass μ ν hp hv hj c.compact k (fun g hg m hmem =>
      Set.indicator_of_mem (show A _ ∈ (C.K : Set G) from hinc g hg m hmem) _)
    change (∫ y, P u b y * k y ∂μ) = _ at hmass
    rw [hval, integral_indicator_const _ hcl.isOpen.measurableSet, Complex.real_smul,
      ← mul_assoc] at hmass
    have hmass' := mul_right_cancel₀ hm hmass
    have hvolW : μ.real W = μ.real (C.K : Set G) := by
      apply Complex.ofReal_injective
      rw [he, mul_comm (δ : ℂ)]
      exact (mul_inv_eq_iff_eq_mul₀ hd).mp hmass'
    have hpre : μ Y = μ (C.K : Set G) :=
      ((measurePreserving_mul_right μ (θ a)⁻¹).comp (measurePreserving_mul_left μ a)).measure_preimage
        C.K.isOpen.measurableSet.nullMeasurableSet
    have hfin : μ Y ≠ ⊤ := hpre.trans_ne C.compact.measure_lt_top.ne
    have hz : μ (Y \ W) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top_of_subset Set.sdiff_subset hfin)).mp
      rw [measureReal_sdiff hw hcl.isOpen.measurableSet hfin, hvolW, measureReal_def, hpre,
        measureReal_def, sub_self]
    have hnull := ((C.K.isOpen.preimage A.continuous).sdiff hcl.isClosed).eq_empty_of_measure_zero hz
    exact (Set.sdiff_eq_empty.mp hnull).trans hwm
  refine ⟨fun y => ⟨fun hy => hfull hy, fun hy => hsub hy⟩, ?_⟩
  intro w hw hphase
  let v : SchwartzBruhat G := ⟨fun g => (μ.real (J : Set G) : ℂ)⁻¹ *
      (subgroupIndicator J hj g * w g),
    ((subgroupIndicator J hj).locallyConstant.comp₂ hw (· * ·)).comp ((μ.real (J : Set G) : ℂ)⁻¹ * ·),
    ((subgroupIndicator J hj).hasCompactSupport.mul_right).mul_left⟩
  have hvf : (v : G → ℂ) = fun g => (μ.real (J : Set G) : ℂ)⁻¹ * (J : Set G).indicator w g := by
    funext g
    change _ * (subgroupIndicator J hj g * w g) = _
    rw [subgroupIndicator_apply]
    by_cases hg : g ∈ (J : Set G)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  have hvs : Function.support v ⊆ (J : Set G) := by
    intro g hg
    by_contra h
    apply hg
    simp only [hvf, Set.indicator_of_notMem h, mul_zero]
  have hcs : Function.support c.f ⊆ (c.K : Set H) := fun m hm => by_contra fun h => hm (c.off_group m h)
  refine ⟨v, ?_, ?_⟩
  · change (∫ g, v g ∂μ) = _
    rw [hvf, integral_const_mul, integral_indicator J.isOpen.measurableSet]
  ext y
  change P v c.f y = C.f (A y)
  by_cases hy : A y ∈ C.K
  · let k : C.K := ⟨A y, hy⟩
    rw [C.on_group k, on_fiber hf hi hv hJ v c.f hvs y (hfull hy)
      ((μ.real (J : Set G) : ℂ)⁻¹ * (ν.real (c.K : Set H) : ℂ)⁻¹ * (C.η k : ℂ)⁻¹)]
    · rw [he, mul_inv]
      field_simp
    · intro g hg m hmem hgy
      let m' : c.K := ⟨m, hmem⟩
      simp only [hvf, Set.indicator_of_mem (show g ∈ (J : Set G) from hg)]
      rw [c.on_group m',
        hphase g hg m' k (congrArg A hgy)]
      ring
  · rw [C.off_group _ hy]
    exact not_ne_iff.mp fun h => hy (hsub (hsupport _ _ hvs hcs h))

end Langlands.Endoscopy.Generic
