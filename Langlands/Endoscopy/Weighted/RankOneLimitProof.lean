import Langlands.Endoscopy.Weighted.RankOneLimit
import Mathlib.Topology.Algebra.Polynomial

/-! # A symmetric correction for a vector of polynomial quotients -/

open Filter Topology MeasureTheory

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe u v w t

/-- The least degree occurring in any component determines the pole order. -/
theorem order : OrderStatement.{u} := by
  classical
  rintro F _ κ n N P ⟨k, i, hi, hk⟩
  have hex : ∃ j, ∃ a, (P a).coeff j ≠ 0 := ⟨i, k, hk⟩
  have hle := (Nat.find_min' hex ⟨k, hk⟩).trans hi
  refine ⟨N - Nat.find hex, ?_, ?_⟩
  · refine ⟨Nat.sub_le _ _, ?_⟩
    rw [Nat.sub_sub_self hle]
    refine ⟨?_, Nat.find_spec hex⟩
    intro a j hj
    by_contra h
    exact Nat.find_min hex hj ⟨a, h⟩
  · rintro d ⟨hd, hzero, hne⟩
    have hmin := Nat.find_min' hex hne
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    have hmax : N - d ≤ Nat.find hex := le_of_not_gt fun h => ha (hzero a _ h)
    rw [le_antisymm hmin hmax, Nat.sub_sub_self hd]

/-- Cancel the common parameter power away from the wall, retaining the unit
in the symmetric difference. -/
private theorem cancel_parameter {F : Type*} [Field F] {N d : ℕ} {x u v q : F}
    (hd : d ≤ N) (hx : x ≠ 0) (hx' : x ≠ 1) (hu : u ≠ 0)
    (h : (x - 1) ^ N * u * v = (x - 1) ^ (N - d) * q) :
    (1 + x⁻¹) ^ d / u * q = (x - x⁻¹) ^ d * v := by
  have hq : (x - 1) ^ d * u * v = q := by
    apply mul_left_cancel₀ (pow_ne_zero (N - d) (sub_ne_zero.mpr hx'))
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    exact h
  have he : (x - 1) * (1 + x⁻¹) = x - x⁻¹ := by
    rw [sub_mul, one_mul, mul_add, mul_one, mul_inv_cancel₀ hx, add_comm (1 : F) x⁻¹,
      add_sub_add_right_eq_sub]
  rw [← he, mul_pow, ← hq, div_mul_eq_mul_div, div_eq_iff hu]
  ac_rfl

/-- After cancellation, each coordinate is the product of a scalar tending to
`2 ^ d / c` and a polynomial evaluated at a parameter tending to zero. -/
theorem vectorLimit : VectorLimitStatement.{u,t} := by
  intro F _ _ κ _ n N d P hP T l χ u c v z hχ hoff hu hc hv
  have hT : Tendsto (fun b => χ b - 1) l (𝓝 0) := by
    simpa only [sub_self] using hχ.sub (tendsto_const_nhds (x := (1 : F)))
  have hscalar : Tendsto (fun b => (1 + (χ b)⁻¹) ^ d / u b) l (𝓝 ((2 : F) ^ d / c)) := by
    simpa only [inv_one, one_add_one_eq_two, Pi.div_def] using
      (((tendsto_const_nhds (x := (1 : F))).add (hχ.inv₀ one_ne_zero)).pow d).div hu hc
  apply tendsto_pi_nhds.mpr
  intro k
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr (hP.2.1 k)
  have hconst : (P k).coeff (N - d) = Q.coeff 0 := by
    rw [hQ]
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul Q (N - d) 0
  have hlim : Tendsto (fun b => Q.eval₂ (MvPolynomial.eval z) (χ b - 1)) l
      (𝓝 (leading P N d z k)) := by
    rw [leading, hconst, ← Polynomial.eval₂_at_zero]
    exact ((Q.continuous_eval₂ (MvPolynomial.eval z)).tendsto 0).comp hT
  simp only [Pi.smul_apply, smul_eq_mul]
  apply (hscalar.mul hlim).congr'
  filter_upwards [hχ.eventually_ne one_ne_zero, hoff, hu.eventually_ne hc, hv]
    with b hb hb' hub hvb
  apply cancel_parameter hP.1 hb hb' hub
  simpa only [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hvb k

/-- A nonzero polynomial component gives a nonvanishing specialization almost
surely, so every real power is continuous at the limiting norm. -/
theorem ratioLimit : RatioLimitStatement.{u,v,w,t} := by
  intro F _ _ _ _ _ T l X _ Y _ μ _ ν _ χ d s h hχ hoff hr
  obtain ⟨κ, _, n, N, η, _, _, z, P, hx, hmeas, heq⟩ := hr
  have hlead : ∀ᵐ p ∂μ.prod ν, leading (P p.1) N d (z p.1 p.2) ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    filter_upwards [hx] with x hx'
    obtain ⟨k, hk⟩ := hx'.2.2.2
    filter_upwards [hx'.1.ae (Langlands.Analysis.ae_eval_ne_zero η n _ hk)] with y hy
    exact fun hzero => hy (congrFun hzero k)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx, hlead, heq] with p hp hne hform
  obtain ⟨u, c, v, hu, hc, hv⟩ := hform
  have hlim := vectorLimit F κ n N d (P p.1) hp.2 T l χ u c v (z p.1 p.2) hχ hoff hu hc
    (hv.mono fun _ hb => hb.1)
  have hpos : 0 < ‖((2 : F) ^ d / c) • leading (P p.1) N d (z p.1 p.2)‖ :=
    norm_pos_iff.mpr (smul_ne_zero (div_ne_zero (pow_ne_zero _ two_ne_zero) hc) hne)
  refine ⟨_, Real.rpow_pos_of_pos hpos s, ?_⟩
  exact (hlim.norm.rpow_const (p := s) (.inl hpos.ne')).congr' (hv.mono fun _ hb => hb.2.symm)

theorem rankOneLimit : RankOneLimitStatement.{u,v,w,t} :=
  ⟨order, vectorLimit, ratioLimit⟩

end Langlands.Endoscopy.Weighted.Unramified.RankOne
