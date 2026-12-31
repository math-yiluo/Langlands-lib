import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalRange
import Langlands.Representation.Archimedean.CompactOrbitTest
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Common finite-dimensional images from bounds on left translates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Langlands.Archimedean Langlands.Analysis InnerProductSpace
open scoped Classical Topology Pointwise InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (R : LocalAction.{w} G) (m : Measure G) [m.IsHaarMeasure] (K : Subgroup G)

omit [T2Space G] in
private theorem translate {f : G → ℂ} (h : Integrates m R.ρ f (R.act m f)) (k : G) (y : R.H) :
    R.ρ k (R.act m f y) = ∫ x, f (k⁻¹ * x) • R.ρ x y ∂m := by
  rw [(h y).2, ← (R.ρ k).integral_comp_comm (h y).1,
    ← integral_mul_left_eq_self (μ := m) (fun x => f (k⁻¹ * x) • R.ρ x y) k]
  simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]

omit [T2Space G] in
private theorem fixed_image {f : G → ℂ} (h : Integrates m R.ρ f (R.act m f))
    (hf : ∀ k ∈ K, ∀ x, f (k * x) = f x) (y : R.H) : R.act m f y ∈ R.fixed K := by
  intro k hk
  rw [translate R m h, (h y).2]
  simp_rw [hf _ (K.inv_mem hk)]

omit [IsTopologicalGroup G] [T2Space G] [m.IsHaarMeasure] in
private theorem unit_inner {f : G → ℂ} (h : Integrates m R.ρ f (R.act m f))
    (he : ∀ x, f x = if x ∈ K then 1 else 0) (hk : MeasurableSet (K : Set G))
    (hm : m K = 1) (hu : R.unit ∈ R.fixed K) (y : R.H) :
    ⟪R.unit, R.act m f y⟫_ℂ = ⟪R.unit, y⟫_ℂ := by
  rw [(h y).2]
  change innerSL ℂ R.unit _ = _
  rw [← (innerSL ℂ R.unit).integral_comp_comm (h y).1]
  have hh (x : G) (hx : x ∈ K) : ⟪R.unit, R.ρ x y⟫_ℂ = ⟪R.unit, y⟫_ℂ := by
    let L : R.H →ₗᵢ[ℂ] R.H := ⟨(R.ρ x).toLinearMap, R.norm x⟩
    have e := L.inner_map_map R.unit y
    change ⟪R.ρ x R.unit, R.ρ x y⟫_ℂ = _ at e
    rw [hu x hx] at e
    exact e
  calc
    _ = ∫ x, (K : Set G).indicator (fun _ => ⟪R.unit, y⟫_ℂ) x ∂m := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ K <;> simp [Set.indicator, *]
    _ = _ := by rw [integral_indicator_const _ hk]; simp [Measure.real, hm]

section Compact
variable (V : Submodule ℂ (K → ℂ))

private def coefficients : Submodule ℂ R.H where
  carrier := {y | ∀ z, (fun k : K => ⟪z, R.ρ k.val y⟫_ℂ) ∈ V}
  zero_mem' := by intro z; simp only [map_zero, inner_zero_right]; exact V.zero_mem
  add_mem' := by
    intro x y hx hy z
    simp only [map_add, inner_add_right]
    exact V.add_mem (hx z) (hy z)
  smul_mem' := by
    intro c y hy z
    simp only [map_smul, inner_smul_right]
    exact V.smul_mem c (hy z)

private abbrev continuousPart := V.comap (ContinuousMap.coeFnLinearMap ℂ)

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem finite_part (hV : FiniteDimensional ℂ V) :
    FiniteDimensional ℂ (continuousPart K V) := by
  let L : continuousPart K V →ₗ[ℂ] V :=
    ((ContinuousMap.coeFnLinearMap ℂ).comp (continuousPart K V).subtype).codRestrict V
      (fun f => f.property)
  refine FiniteDimensional.of_injective (V₂ := V) L ?_
  intro f g h
  exact Subtype.ext (ContinuousMap.ext fun k => congrFun (congrArg Subtype.val h) k)

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem small [CompactSpace K] (hV : FiniteDimensional ℂ V) :
    ∃ U ∈ 𝓝 (1 : K), ∀ y ∈ coefficients R K V, ‖y‖ = 1 → y ∈ smallDisplacementSet K R.ρ U := by
  let W := continuousPart K V
  let : FiniteDimensional ℂ W := finite_part K V hV
  let B := Metric.closedBall (0 : W) 1
  let N := {p : W × K | ‖p.1.val 1 - p.1.val p.2‖ < 1 / 32}
  have hN : IsOpen N := by
    have h : Continuous (fun p : W × K => p.1.val) := continuous_subtype_val.comp continuous_fst
    exact isOpen_lt ((h.eval continuous_const).sub (h.eval continuous_snd)).norm continuous_const
  have hb : B ×ˢ ({1} : Set K) ⊆ N := by
    rintro ⟨f,k⟩ ⟨_,hk⟩
    obtain rfl := Set.mem_singleton_iff.mp hk
    simp [N]
  obtain ⟨A,U,_,ho,ha,hu,hs⟩ := generalized_tube_lemma (isCompact_closedBall (0 : W) 1)
    isCompact_singleton hN hb
  refine ⟨U, ho.mem_nhds (hu rfl), fun y hy hn => ⟨hn, ?_⟩⟩
  intro k hk
  let c : C(K,ℂ) := ⟨fun t => ⟪y, R.ρ t.val y⟫_ℂ,
    continuous_const.inner ((R.continuous y).comp continuous_subtype_val)⟩
  let b : W := ⟨c, hy y⟩
  have hB : b ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖c‖ ≤ 1
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    exact (norm_inner_le_norm _ _).trans (by rw [R.norm, hn, one_mul])
  have he : ‖⟪y, R.ρ (1 : G) y⟫_ℂ - ⟪y, R.ρ k.val y⟫_ℂ‖ < 1 / 32 :=
    hs (show (b,k) ∈ A ×ˢ U from ⟨ha hB, hk⟩)
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hn] at he
  have hr := (Complex.re_le_norm _).trans he.le
  change (((1 : ℝ) : ℂ) ^ 2 - ⟪y, R.ρ k.val y⟫_ℂ).re ≤ 1 / 32 at hr
  simp at hr
  have hd := norm_sub_sq (𝕜 := ℂ) y (R.ρ k.val y)
  rw [R.norm, hn, norm_sub_rev] at hd
  change _ = (1 : ℝ)^2 - 2 * (⟪y, R.ρ k.val y⟫_ℂ).re + 1^2 at hd
  nlinarith

omit [SecondCountableTopology G] in
private theorem finite_coefficients [CompactSpace K] (hV : FiniteDimensional ℂ V)
    (ha : Langlands.Archimedean.IsAdmissible R.ρ K) : FiniteDimensional ℂ (coefficients R K V) := by
  let C : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let ν := Measure.haarMeasure C
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  have hc : IsContinuousRepresentation R.ρ := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨g,v⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun p : G × R.H => ‖p.2 - v‖ + ‖R.ρ p.1 v - R.ρ g v‖)
        (𝓝 (g,v)) (𝓝 0) := by
      have h : Continuous (fun p : G × R.H => ‖p.2 - v‖ + ‖R.ρ p.1 v - R.ρ g v‖) :=
        (continuous_snd.sub continuous_const).norm.add
          (((R.continuous v).comp continuous_fst).sub continuous_const).norm
      simpa using h.tendsto (g,v)
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro p
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R.ρ p.1 v) _).trans ?_
    rw [← map_sub, R.norm]
  obtain ⟨U,hU,h⟩ := small R K V hV
  obtain ⟨A,hA,hsmall⟩ := exists_finiteRank_smallDisplacement K ν R.ρ hc ha
    (fun k => R.norm k.val) hU
  let L := A.toLinearMap.rangeRestrict.comp (coefficients R K V).subtype
  refine FiniteDimensional.of_injective (V₂ := A.range) L ?_
  apply (injective_iff_map_eq_zero L).mpr
  intro x hx
  have he : A x.val = 0 := congrArg Subtype.val hx
  by_contra hn
  have ne : x.val ≠ 0 := fun he => hn (Subtype.ext he)
  have norm := NormedSpace.norm_normalize ne
  have mem : NormedSpace.normalize x.val ∈ coefficients R K V :=
    (coefficients R K V).smul_of_tower_mem (‖x.val‖⁻¹) x.property
  have hz : A (NormedSpace.normalize x.val) = 0 := by
    rw [NormedSpace.normalize, ← Complex.coe_smul, map_smul, he, smul_zero]
  have hl := hsmall _ (h _ mem norm)
  rw [hz, zero_sub, norm_neg, norm] at hl
  norm_num at hl

omit [T2Space G] in
private theorem coeff_integral [CompactSpace K] (hV : FiniteDimensional ℂ V)
    {f : G → ℂ} (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ x, (fun k : K => f (k.val⁻¹ * x)) ∈ V)
    (h : Integrates m R.ρ f (R.act m f)) (y : R.H) :
    R.act m f y ∈ coefficients R K V := by
  intro z
  let W := continuousPart K V
  have : FiniteDimensional ℂ W := finite_part K V hV
  let F : C(G × K, ℂ) := ⟨fun p => f (p.2.val⁻¹ * p.1) * ⟪z, R.ρ p.1 y⟫_ℂ,
    (hc.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst)).mul
      (continuous_const.inner ((R.continuous y).comp continuous_fst))⟩
  have hF (x : G) : F.curry x ∈ W := by
    change (fun k : K => f (k.val⁻¹ * x) * ⟪z, R.ρ x y⟫_ℂ) ∈ V
    simp_rw [mul_comm _ (⟪z, R.ρ x y⟫_ℂ)]
    exact V.smul_mem _ (ht x)
  let P : G → W := fun x => ⟨F.curry x, hF x⟩
  have hP : Continuous P := F.curry.continuous.subtype_mk _
  have hS : HasCompactSupport P := by
    have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
    apply HasCompactSupport.of_support_subset_isCompact (hK.mul hs)
    intro x hx
    by_contra hn
    apply hx
    apply Subtype.ext
    apply ContinuousMap.ext
    intro k
    have hz : f (k.val⁻¹ * x) = 0 := by
      by_contra he
      exact hn ⟨k.val, k.property, k.val⁻¹ * x, subset_tsupport f he, mul_inv_cancel_left _ _⟩
    change f (k.val⁻¹ * x) * _ = 0
    rw [hz, zero_mul]
  have hi := hP.integrable_of_hasCompactSupport (μ := m) hS
  have he : (fun k : K => ⟪z, R.ρ k.val (R.act m f y)⟫_ℂ) =
      ⇑(W.subtypeL (∫ x, P x ∂m)) := by
    rw [← W.subtypeL.integral_comp_comm hi]
    funext k
    rw [ContinuousMap.integral_apply (W.subtypeL.integrable_comp hi), (h y).2,
      ← (R.ρ k.val).integral_comp_comm (h y).1]
    change innerSL ℂ z _ = _
    rw [← (innerSL ℂ z).integral_comp_comm ((R.ρ k.val).integrable_comp (h y).1),
      ← integral_mul_left_eq_self (μ := m) (fun x => W.subtypeL (P x) k) k.val]
    apply integral_congr_ae
    filter_upwards with x
    change ⟪z, R.ρ k.val (f x • R.ρ x y)⟫_ℂ =
      f (k.val⁻¹ * (k.val * x)) * ⟪z, R.ρ (k.val * x) y⟫_ℂ
    rw [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul, inner_smul_right]
  rw [he]
  exact (∫ x, P x ∂m).property

end Compact

theorem localRange : LocalRangeStatement.{w} := by
  intro hlocal G _ _ _ _ _ _ _ R m _ K
  have hi := (hlocal R m).1
  refine ⟨fun f hf => fixed_image R m K (hi f hf), ?_, ?_⟩
  · intro hk hm e
    have he (x : G) : e x = if x ∈ K then 1 else 0 := rfl
    have he' : e = (K : Set G).indicator (fun _ => (1 : ℂ)) := by
      funext x
      simp [he, Set.indicator]
    have hint : Integrable e m := by
      rw [he', integrable_indicator_iff hk]
      exact integrableOn_const (by simp [hm])
    have hfix (y) : R.act m e y ∈ R.fixed K := by
      apply fixed_image R m K (hi e hint)
      intro k h x
      simp only [he, K.mul_mem_cancel_left h]
    refine ⟨hint, ?_, ?_⟩
    · intro hz
      ext y
      exact hz.le (hfix y)
    · intro hu y
      have hu' : R.unit ∈ R.fixed K := hu.ge (Submodule.subset_span (Set.mem_singleton R.unit))
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hu.le (hfix y))
      have hc := unit_inner R m K (hi e hint) he hk hm hu' y
      rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, R.norm_unit] at hc
      have : a = ⟪R.unit, y⟫_ℂ := by simpa using hc
      rw [← this, ha]
  · intro hk ha V hV
    have : CompactSpace K := isCompact_iff_compactSpace.mp hk
    refine ⟨coefficients R K V, finite_coefficients R K V hV ha, ?_⟩
    intro f hc hs ht
    exact coeff_integral R m K V hV hc hs ht (hi f (hc.integrable_of_hasCompactSupport hs))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
