import Langlands.Covering.KazhdanPatterson.KPArchPolarOverlap
import Langlands.Covering.KazhdanPatterson.KPArchSmoothRadialTransfer

/-! # Smooth real half-angle transfer across the polar cut -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology
open Real Set Filter
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

/-- Half-angle formula on the chart opposite the principal one. -/
def oppositeHalfTransfer (f : G → ℂ) (g : G) : ℂ :=
  (realSkew g / √(lengthParam g - realTrace g) / (2 * lengthParam g)) •
    f (radialRep (2 : ℝ)⁻¹ g)

private theorem opposite_sqrt {g : G} (hg : -g ∈ polarDomain) :
    √(lengthParam g + realTrace g) = |realSkew g| / √(lengthParam g - realTrace g) := by
  have hm : 0 < lengthParam g - realTrace g := by
    simpa only [lengthParam_neg, realTrace_neg, sub_eq_add_neg] using hg.2
  have hd : 0 < g.val.det := by simpa only [polar_det_neg] using hg.1
  have hl : (lengthParam g + realTrace g) * (lengthParam g - realTrace g) = realSkew g ^ 2 := by
    linear_combination polar_length_sq hd
  rw [eq_div_iff (sqrt_pos.2 hm).ne', ← Real.sqrt_mul' _ hm.le, hl, Real.sqrt_sq_eq_abs]

namespace PolarSection
variable {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* G} (σ : PolarSection p) (χ : p.ker →* ℂ)

theorem transfer_opposite (hc : p.ker ≤ Subgroup.center E) {z : E} (hz : p z = -1)
    (ho : ∀ g : G, 0 < g.val.det → 0 < realSkew g → σ.lift g = σ.lift (-g) * z)
    (k : p.ker) (hk : k.val = z ^ 2) (hχ : χ k = -1)
    (f : G → ℂ) (e : E) (he : -p e ∈ polarDomain) :
    σ.transfer χ f e = χ (σ.factor (e * z⁻¹)) * oppositeHalfTransfer f (p e) := by
  have hp : p (e * z⁻¹) = -p e := by simp [hz]
  have hm : p (e * z⁻¹) ∈ polarDomain := hp.symm ▸ he
  have hd : 0 < (p e).val.det := by simpa only [polar_det_neg] using he.1
  have hw := opposite_sqrt he
  rcases lt_trichotomy (realSkew (p e)) 0 with h | h | h
  · have hg := polar_mem_of_skew hd h.ne
    have ht := ho (-p e) he.1 (by rw [realSkew_neg]; exact neg_pos.mpr h)
    rw [neg_neg] at ht
    have hfac : σ.factor e = k * σ.factor (e * z⁻¹) := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, factor_val σ hg, factor_val σ hm, hp, ht, mul_inv_rev,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Subgroup.mem_center_iff.mp (hc k.property) e, hk, sq]
      group
    rw [transfer, ite_eq_left hg, hfac, map_mul, hχ, halfTransfer, hw, abs_of_neg h,
      neg_div, neg_div, neg_smul, oppositeHalfTransfer]
    ring
  · have hf : halfTransfer f (p e) = 0 := by simp [halfTransfer, hw, h]
    simp [transfer, hf, oppositeHalfTransfer, h]
  · have hg := polar_mem_of_skew hd h.ne'
    have hfac : σ.factor e = σ.factor (e * z⁻¹) := by
      apply Subtype.ext
      rw [factor_val σ hg, factor_val σ hm, hp, ho _ hd h, mul_inv_rev, mul_assoc]
    rw [transfer, ite_eq_left hg, hfac, halfTransfer, hw, abs_of_pos h, oppositeHalfTransfer]

end PolarSection

private theorem smooth_polar_entries :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (realTrace (𝕜 := ℝ)) ∧
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (realSkew (𝕜 := ℝ)) := by
  have h (i j : Fin 2) : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (fun g : G => (project g).val i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contMDiff.comp
      (Units.contMDiff_val.comp smooth_project)
  exact ⟨(h 0 0).add (h 1 1), (h 0 1).sub (h 1 0)⟩

private theorem smooth_sqrt_at {u : G → ℝ} {g : G}
    (hu : ContMDiffAt 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ u g) (hp : 0 < u g) :
    ContMDiffAt 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (fun x => √(u x)) g := by
  have h : ContDiffAt ℝ ∞ Real.sqrt (u g) := contDiffAt_id.sqrt hp.ne'
  exact h.contMDiffAt.comp g hu

theorem smooth_lengthParam : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (lengthParam (𝕜 := ℝ)) := by
  have he (g : G) : lengthParam g = √(excess (project g) + 4) := by
    rw [← lengthParam_sq, Real.sqrt_sq (lengthParam_pos _).le]
  rw [funext he]
  intro g
  apply smooth_sqrt_at (((smooth_excess.comp smooth_project).add contMDiff_const) g)
  exact add_pos_of_nonneg_of_pos (excess_nonneg _ (norm_det_project g)) (by norm_num)

variable {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ f)
  (hk : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)

include hf hk in
private theorem smooth_half_radial :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun g => f (radialRep (2 : ℝ)⁻¹ g)) := by
  simpa using smooth_comp_radialRep (show 0 < (2 : ℕ) by decide) hf hk

include hf hk in
theorem smooth_halfTransfer {g : G} (hg : g ∈ polarDomain) :
    ContMDiffAt 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (halfTransfer f) g := by
  have hs := smooth_sqrt_at ((smooth_lengthParam.add smooth_polar_entries.1) g) hg.2
  exact (hs.div₀ (contMDiffAt_const.mul (smooth_lengthParam g))
    (mul_pos zero_lt_two (lengthParam_pos g)).ne').smul (smooth_half_radial hf hk g)

include hf hk in
theorem smooth_oppositeHalfTransfer {g : G} (hg : -g ∈ polarDomain) :
    ContMDiffAt 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (oppositeHalfTransfer f) g := by
  have hm : 0 < lengthParam g - realTrace g := by
    simpa only [lengthParam_neg, realTrace_neg, sub_eq_add_neg] using hg.2
  have hs := smooth_sqrt_at ((smooth_lengthParam.sub smooth_polar_entries.1) g) hm
  exact (((smooth_polar_entries.2 g).div₀ hs (sqrt_pos.2 hm).ne').div₀
    (contMDiffAt_const.mul (smooth_lengthParam g)) (mul_pos zero_lt_two (lengthParam_pos g)).ne').smul
      (smooth_half_radial hf hk g)

namespace PolarSection
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} (σ : PolarSection p) (χ : p.ker →* ℂ)

include hf hk in
/-- Local expression through the covering projection, including the negative trace ray. -/
theorem smooth_transfer (hp : IsCoveringMap p) (hc : p.ker ≤ Subgroup.center E)
    (hχ : ∀ z : E, p z = -1 → ∃ k : p.ker, k.val = z ^ 2 ∧ χ k = -1) (e : E) :
    ∃ F : G → ℂ, ContMDiffAt 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ F (p e) ∧
      ∀ᶠ x in 𝓝 e, σ.transfer χ f x = F (p x) := by
  have : DiscreteTopology p.ker := (hp 1).1
  have hfac (x : E) (hx : p x ∈ polarDomain) : ∀ᶠ y in 𝓝 x, σ.factor y = σ.factor x :=
    (σ.continuousAt_factor hp hx).eventually (show ∀ᶠ k in 𝓝 (σ.factor x), k = σ.factor x by simp [nhds_discrete])
  by_cases hg : p e ∈ polarDomain
  · refine ⟨fun g => χ (σ.factor e) * halfTransfer f g,
      ((contDiffAt_const (c := χ (σ.factor e))).mul contDiffAt_id).contMDiffAt.comp (p e) (smooth_halfTransfer hf hk hg), ?_⟩
    filter_upwards [hfac _ hg, hp.continuous.continuousAt (isOpen_polarDomain.mem_nhds hg)] with x hx hx'
    rw [transfer, ite_eq_left (show p x ∈ polarDomain from hx'), hx]
  rcases (Matrix.GeneralLinearGroup.det_ne_zero (p e)).lt_or_gt with hd | hd
  · refine ⟨fun _ => 0, contMDiffAt_const, ?_⟩
    have hdet : Continuous (fun x => (p x).val.det) :=
      contDiff_det.continuous.comp (Units.continuous_val.comp hp.continuous)
    filter_upwards [hdet.continuousAt.eventually (gt_mem_nhds hd)] with x hx
    exact ite_eq_right (show p x ∉ polarDomain from fun h => (not_lt_of_ge (le_of_lt hx)) h.1)
  have hm : -p e ∈ polarDomain := by
    refine ⟨by rw [polar_det_neg]; exact hd, ?_⟩
    rw [lengthParam_neg, realTrace_neg]
    have h := le_of_not_gt (show ¬0 < lengthParam (p e) + realTrace (p e) from fun h => hg ⟨hd, h⟩)
    linarith [lengthParam_pos (p e)]
  obtain ⟨z, hz, ho⟩ := σ.exists_overlap hp
  obtain ⟨k, hz₂, hχk⟩ := hχ z hz
  have he : p (e * z⁻¹) ∈ polarDomain := by simpa [hz] using hm
  refine ⟨fun g => χ (σ.factor (e * z⁻¹)) * oppositeHalfTransfer f g,
    ((contDiffAt_const (c := χ (σ.factor (e * z⁻¹)))).mul contDiffAt_id).contMDiffAt.comp (p e) (smooth_oppositeHalfTransfer hf hk hm), ?_⟩
  have ht : Tendsto (fun x => x * z⁻¹) (𝓝 e) (𝓝 (e * z⁻¹)) :=
    (continuous_id.mul continuous_const).continuousAt
  filter_upwards [ht.eventually (hfac _ he), ht.eventually (hp.continuous.continuousAt.eventually_mem
    (isOpen_polarDomain.mem_nhds he))] with x hx hx'
  have hx'' : -p x ∈ polarDomain := by simpa [hz] using hx'
  rw [σ.transfer_opposite χ hc hz ho k hz₂ hχk f x hx'', hx]

end PolarSection
end Langlands.KazhdanPatterson.KPArchRadial
