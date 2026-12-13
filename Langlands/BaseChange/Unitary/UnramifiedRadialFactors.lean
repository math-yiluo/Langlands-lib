import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining

noncomputable section

open Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

namespace RootData

theorem c_inv (χ : B.UnramifiedCharacter) (w : B.W) :
    (R.c χ w)⁻¹ = (R.cNum χ w)⁻¹ * R.cDen χ w := by
  rw [mul_comm, ← div_eq_mul_inv, ← inv_div, cNum, cDen, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [rankOneC, factorNum, factorDen]
  cases R.kind i <;> rfl

private theorem sub_ne_zero_of_small {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

private theorem mul_small {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

theorem factorNum_ne_zero (i : Fin R.count) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    R.factorNum i z ≠ 0 := by
  have hq : 1 < (R.kind i).qRoot T.q := one_lt_pow₀ T.one_lt_q (R.positive_degree i).ne'
  have hq' : ‖((R.kind i).qRoot T.q : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  have hd := R.positive_degree i
  unfold factorNum
  cases h : R.kind i with
  | reduced f =>
    rw [h] at hq'
    exact sub_ne_zero_of_small (mul_small hq' hz)
  | multipliable f =>
    rw [h] at hq' hd
    change 0 < f at hd
    have hb : ‖(((Real.sqrt (((RankOneKind.multipliable f).qHalf T.q : ℝ)))⁻¹ : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply inv_lt_one_of_one_lt₀
      rw [Real.lt_sqrt zero_le_one, one_pow, RankOneKind.qHalf]
      exact_mod_cast (show 1 < T.q ^ (2 * f) from one_lt_pow₀ T.one_lt_q (by omega))
    apply mul_ne_zero
    · exact sub_ne_zero_of_small (mul_small (mul_small hq' hb.le) hz)
    · rw [← sub_neg_eq_add]
      apply sub_ne_zero_of_small
      rw [norm_neg]
      exact mul_small hb hz

theorem cNum_ne_zero {χ : B.UnramifiedCharacter} (hu : χ.IsUnitary) (w : B.W) :
    R.cNum χ w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => R.factorNum_ne_zero i (hu _).le

theorem c_ne_zero_inCone {χ : B.UnramifiedCharacter} {w : B.W}
    (hc : R.InConvergenceCone χ w) : R.c χ w ≠ 0 := by
  have hn : R.cNum χ w ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => R.factorNum_ne_zero i (hc i hi).le
  have hd : R.cDen χ w ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    unfold factorDen
    cases R.kind i with
    | reduced _ => exact sub_ne_zero_of_small (hc i hi)
    | multipliable _ =>
      rw [pow_two]
      exact sub_ne_zero_of_small (mul_small (hc i hi) (hc i hi).le)
  have he := R.c_inv χ w
  intro h
  rw [h, inv_zero] at he
  exact mul_ne_zero (inv_ne_zero hn) hd he.symm

theorem tendsto_cNum {ι : Type*} {l : Filter ι} {χ : B.UnramifiedCharacter}
    {χs : ι → B.UnramifiedCharacter}
    (hc : ∀ t, Tendsto (fun s => ((χs s).toMonoidHom t : ℂ)) l (𝓝 (χ.toMonoidHom t : ℂ)))
    (w : B.W) : Tendsto (fun s => R.cNum (χs s) w) l (𝓝 (R.cNum χ w)) := by
  unfold cNum
  refine tendsto_finsetProd _ fun i _ => ?_
  have hf : Continuous (R.factorNum i) := by
    unfold factorNum
    cases R.kind i <;> simp only <;> fun_prop
  exact hf.continuousAt.tendsto.comp (hc _)

end RootData

theorem TorusCoordinates.radialTwist_tendsto (T : TorusCoordinates B)
    (χ : B.UnramifiedCharacter) (ν : T.Lattice →+ ℝ) (t : B.borel.M) :
    Tendsto (fun s : ℝ => ((T.radialTwist χ ν s).toMonoidHom t : ℂ)) (𝓝[>] 0)
      (𝓝 (χ.toMonoidHom t : ℂ)) := by
  let F : ℝ → ℂ := fun s => (χ.toMonoidHom t : ℂ) * Real.exp (-s * ν (T.valuation t).toAdd)
  have h : Continuous F := by unfold F; fun_prop
  have he : F 0 = (χ.toMonoidHom t : ℂ) := by simp [F]
  change Tendsto F (𝓝[>] 0) _
  rw [← he]
  exact h.continuousWithinAt.tendsto

theorem RootData.radialTwist_inCone {χ : B.UnramifiedCharacter} (hu : χ.IsUnitary)
    {ν : T.Lattice →+ ℝ} (hν : ∀ i, 0 < ν (R.coroot i)) {s : ℝ} (hs : 0 < s) (w : B.W) :
    R.InConvergenceCone (T.radialTwist χ ν s) w := by
  intro i _
  change ‖(χ.toMonoidHom (T.atUniformizer (R.coroot i)) : ℂ) *
    (Real.exp (-s * ν (T.valuation (T.atUniformizer (R.coroot i))).toAdd) : ℂ)‖ < 1
  rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), TorusCoordinates.atUniformizer, T.valuation_uniformizer,
    Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (hν i)

end Langlands.BaseChange.Unitary.PrincipalSeries
