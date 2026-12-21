import Langlands.Endoscopy.Tempered.ExponentialDirectionStatement

/-! # Scaled displacements for conjugation by an exponential -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe g a

private theorem displacement {F : Type} [NontriviallyNormedField F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] (t : F) (k l w : A) (h : k * l = 1) :
    (t • (k - 1) * w - w * t • (k - 1)) * l = t • (k * w * l - w) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, sub_mul k 1 w, mul_sub,
    one_mul, mul_one, sub_sub_sub_cancel_right, sub_mul, mul_assoc w k l, h, mul_one]

theorem exponentialDirection : ExponentialDirectionStatement.{g,a} := by
  intro F _ _ _ A _ _ _ G _ _ _ Y _ _ _ _ _ i ρ e hi hρ he h1 hexp hact p hp X z u hu
  let t (n : ℕ) := (p : F) ^ (n + 1)
  have ht : Tendsto t atTop (𝓝 0) := hp.comp (tendsto_add_atTop_nat 1)
  have ht' : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall fun n => pow_ne_zero _ p.ne_zero⟩
  have hx : Tendsto (fun n => t n • X) atTop (𝓝 0) := by
    simpa only [zero_smul] using ht.smul_const X
  let k (n : ℕ) := e (t n • X)
  have hk : Tendsto k atTop (𝓝 1) := by
    rw [← h1]
    exact (e.continuousAt he).tendsto.comp hx
  have hd : HasDerivAt (fun s : F => exp (s • i X)) (i X) 0 := by
    have hb : (0 : F) • i X ∈ Metric.eball (0 : A) (expSeries F A).radius := by
      rw [zero_smul, Metric.mem_eball, edist_self]
      exact exponentialPositiveRadius F A
    simpa only [zero_smul, exp_zero, one_mul] using
      hasDerivAt_exp_smul_const_of_mem_ball (i X) (0 : F) hb
  let d (n : ℕ) := (t n)⁻¹ • (ρ (k n) - 1)
  have hd' : Tendsto d atTop (𝓝 (i X)) := by
    apply ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht').congr'
    filter_upwards [hx.eventually (e.open_source.mem_nhds he)] with n hn
    simp only [d, k, hexp _ hn, map_smul, Function.comp_apply, zero_add, zero_smul, exp_zero]
  have hl : Tendsto (fun n => ρ (k n)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one, map_one] using (hρ.tendsto _).comp hk.inv
  refine ⟨k, hk, hi.tendsto_nhds_iff.mpr ?_⟩
  let f := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hdq : Tendsto (fun q : ℕ × Y => d q.1) f (𝓝 (i X)) := hd'.comp tendsto_fst
  have hw : Tendsto (fun q : ℕ × Y => i q.2) f (𝓝 (i z)) :=
    (hi.continuous.tendsto _).comp tendsto_snd
  have hlq : Tendsto (fun q : ℕ × Y => ρ (k q.1)⁻¹) f (𝓝 1) := hl.comp tendsto_fst
  have hm := ((hdq.mul hw).sub (hw.mul hdq)).mul hlq
  rw [mul_one, ← hu] at hm
  apply hm.congr'
  apply Eventually.of_forall
  rintro ⟨n, w⟩
  simp only [Function.comp_apply, Units.smul_def, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, map_smul, map_sub, hact]
  exact displacement (t n)⁻¹ _ _ _ (by rw [← map_mul, mul_inv_cancel, map_one])

end Langlands.Endoscopy.Tempered
