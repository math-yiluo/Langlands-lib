import Langlands.Endoscopy.EllipticSL2.RealConeTransfer

/-! # Real elliptic stable limits and the possible cone values -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra Topology
open MeasureTheory Filter

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology orbitMeasurable
attribute [local instance] torus_isTopologicalGroup torus_compact torus_t2 sl2_locallyCompact orbitBorel
set_option autoImplicit false

/-- Sum of the two cone integrals. -/
def stable {x : ℝ} (hx : x ^ 2 = 1) : groupTests →ₗ[ℂ] ℂ :=
  form hx (by norm_num : (1 : ℝ) ^ 2 = 1) + form hx (by norm_num : (-1 : ℝ) ^ 2 = 1)

variable {d : ℝ} [Fact (¬ IsSquare d)] {z₀ : Torus d}

omit [Fact (¬ IsSquare d)] in
lemma inv_central (hz : z₀.val.val.im = 0) : z₀⁻¹ = z₀ := by
  apply Subtype.ext
  apply Units.ext
  rw [torus_inv_val]
  ext <;> simp [hz]

theorem side_neBot {ε : ℝ} (he : ε ^ 2 = 1) (hz : z₀.val.val.im = 0) :
    NeBot (𝓝[{z : Torus d | 0 < ε * z.val.val.im}] z₀) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro U hU
  have hi : Tendsto (fun z : Torus d => z⁻¹) (𝓝 z₀) (𝓝 z₀) := by
    simpa only [inv_central hz] using (continuous_inv.tendsto z₀)
  obtain ⟨w, hw, hwU, hiU⟩ := (dense_regular d).inter_nhds_nonempty (inter_mem hU (hi hU))
  have hε : ε ≠ 0 := by rintro rfl; norm_num at he
  rcases lt_or_gt_of_ne (mul_ne_zero hε hw) with h | h
  · refine ⟨w⁻¹, hiU, ?_⟩
    change 0 < ε * (w⁻¹).val.val.im
    rw [torus_inv_val]
    simpa using h
  · exact ⟨w, hwU, h⟩

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

theorem tendsto_scaled (f : groupTests) (hz : z₀.val.val.im = 0) :
    Tendsto (fun z : Torus d => |z.val.val.im| • groupOrbit μ f.val (scaled z (-1)))
      (𝓝[{z : Torus d | 0 < z.val.val.im}] z₀)
      (𝓝 ((RealPlane.scale μ (negative d) : ℝ) •
        form (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1) f)) := by
  have hi : Tendsto (fun z : Torus d => z⁻¹) (𝓝[{z : Torus d | 0 < z.val.val.im}] z₀)
      (𝓝[{z : Torus d | 0 < -1 * z.val.val.im}] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [inv_central hz] using (continuous_inv.tendsto z₀).mono_left
        (nhdsWithin_le_nhds (s := {z : Torus d | 0 < z.val.val.im}))
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w.val.val.im)
    rw [torus_inv_val]
    simpa using hw
  refine ((tendsto_groupOrbit (by norm_num : (-1 : ℝ) ^ 2 = 1) μ f hz).comp hi).congr' ?_
  filter_upwards with w
  simp only [Function.comp_apply, scaled_neg_one, torus_inv_val, QuadraticAlgebra.im_star, abs_neg]

theorem tendsto_sum (f : groupTests) (hz : z₀.val.val.im = 0) :
    Tendsto (fun z : Torus d => |z.val.val.im| • ellipticSum μ (-1) z f.val)
      (𝓝[{z : Torus d | 0 < z.val.val.im}] z₀)
      (𝓝 ((RealPlane.scale μ (negative d) : ℝ) • stable (re_sq hz) f)) := by
  have hp := tendsto_groupOrbit (by norm_num : (1 : ℝ) ^ 2 = 1) μ f hz
  simp only [one_mul] at hp
  simp only [ellipticSum, orbitRep, stable, LinearMap.add_apply, smul_add]
  exact hp.add (tendsto_scaled μ f hz)

variable [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
  [dt.IsHaarMeasure]

include dt in
theorem sum_eq {f g : groupTests} (h : SameRealRegularIntegrals μ f g)
    {z : Torus d} (hz : z.val.val.im ≠ 0) :
    ellipticSum μ (-1) z f.val = ellipticSum μ (-1) z g.val := by
  obtain ⟨m,hm,-⟩ := exists_realTransfer 1 μ dt 1
  have hν := hm z hz
  have he := h.1 (AlgebraicClosure ℝ) d z hz (-1) (neg_one_not_norm d) dt (m z hz) hν
  have hc (k : groupTests) := test_continuous matrixCoords_proper.continuous k
  rw [Geometric.stableIntegral_eq, Geometric.stableIntegral_eq,
    hν.orbitValue_eq hz (hc f) f.property.1, hν.orbitValue_eq hz (hc f) f.property.1,
    hν.orbitValue_eq hz (hc g) g.property.1, hν.orbitValue_eq hz (hc g) g.property.1,
    ← add_div, ← add_div] at he
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (hν.mass_pos hz).ne')).mp he

include dt in
theorem stable_eq {f g : groupTests} (h : SameRealRegularIntegrals μ f g)
    (hz : z₀.val.val.im = 0) : stable (re_sq hz) f = stable (re_sq hz) g := by
  have : NeBot (𝓝[{z : Torus d | 0 < z.val.val.im}] z₀) := by
    simpa only [one_mul] using side_neBot (by norm_num : (1 : ℝ) ^ 2 = 1) hz
  have hs : (RealPlane.scale μ (negative d) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (RealPlane.scale_pos μ (negative d)).ne'
  apply smul_right_injective ℂ hs
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_sum μ f hz) (tendsto_sum μ g hz) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hp : 0 < z.val.val.im)
  rw [sum_eq μ dt h hp.ne']

include dt in
/-- The only constraint on the two cone integrals at each endpoint, when keeping
all stable regular integrals fixed, is their sum. -/
theorem exists_forms_fixed_regular_iff (f₀ : groupTests) (p m : ℝ → ℂ) :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧ ∀ (z : Torus d) (hz : z.val.val.im = 0),
      form (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1) f = p z.val.val.re ∧
      form (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1) f = m z.val.val.re) ↔
    ∀ (z : Torus d) (hz : z.val.val.im = 0),
      p z.val.val.re + m z.val.val.re = stable (re_sq hz) f₀ := by
  constructor
  · rintro ⟨f,hf,h⟩ z hz
    rw [← stable_eq μ dt hf hz, stable, LinearMap.add_apply, (h z hz).1, (h z hz).2]
  intro h
  obtain ⟨f,hf,hv⟩ := exists_signed_fixed_regular μ dt f₀ (fun x => p x - m x)
  refine ⟨f,hf,fun z hz => ?_⟩
  have hu := (stable_eq μ dt hf hz).trans (h z hz).symm
  have hd := hv z hz
  rw [stable, LinearMap.add_apply] at hu
  rw [signed, LinearMap.sub_apply] at hd
  constructor
  · linear_combination (hu + hd) / 2
  · linear_combination (hu - hd) / 2

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
