import Langlands.Analysis.Meromorphic.GammaRegularizedMellin
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Scaling the reciprocal complex Gamma factor -/

noncomputable section

open Complex Filter Topology

namespace Langlands.KazhdanPatterson

private theorem deriv_inv_Gamma_neg_nat_ne_zero (m : ℕ) :
    deriv (fun z : ℂ => (Gamma z)⁻¹) (-(m : ℂ)) ≠ 0 := by
  let g (z : ℂ) := (Gamma z)⁻¹
  let a := -(m : ℂ)
  let b (z : ℂ) := (∏ i : Fin m, (z + (i.val : ℂ))) * g (z + ((m + 1 : ℕ) : ℂ))
  have hb : Differentiable ℂ b :=
    (Differentiable.fun_finsetProd fun i _ => differentiable_id.add_const (i.val : ℂ)).mul
      (differentiable_one_div_Gamma.comp (differentiable_id.add_const _))
  have hb₀ : b a ≠ 0 := by
    change (∏ i : Fin m, (a + (i.val : ℂ))) * g (a + ((m + 1 : ℕ) : ℂ)) ≠ 0
    apply mul_ne_zero
    · refine Finset.prod_ne_zero_iff.mpr fun i _ hi => ?_
      have he : (i.val : ℂ) = (m : ℂ) := by
        dsimp only [a] at hi
        linear_combination hi
      exact i.isLt.ne (Nat.cast_injective he)
    · have h : a + ((m + 1 : ℕ) : ℂ) = 1 := by simp [a, Nat.cast_succ]
      change (Gamma (a + ((m + 1 : ℕ) : ℂ)))⁻¹ ≠ 0
      rw [h, Gamma_one, inv_one]
      exact one_ne_zero
  have hg : g = fun z => (z + (m : ℂ)) * b z := by
    funext z
    change (Gamma z)⁻¹ = (z + (m : ℂ)) * b z
    rw [TruncatedMellin.inv_gamma_eq_denominator_mul (m + 1) z]
    simp only [TruncatedMellin.denominator, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, b, g]
    ring
  change deriv g a ≠ 0
  rw [hg]
  have h : HasDerivAt (fun z : ℂ => (z + (m : ℂ)) * b z) (b a) a := by
    simpa only [Pi.mul_def, id_eq, a, neg_add_cancel, one_mul, zero_mul, add_zero, zero_add] using
      (((hasDerivAt_id a).add_const (m : ℂ)).mul (hb a).hasDerivAt)
  rwa [h.deriv]

/-- Every zero of reciprocal Gamma cancels in the ratio of the reciprocal complex
Tate Gamma factor at a natural multiple of the argument to reciprocal Gamma. -/
theorem exists_differentiable_scaledGammaComplex_ratio (n : ℕ) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧
      ∀ z, R z * (Gamma z)⁻¹ = (Gammaℂ ((n : ℂ) * z))⁻¹ := by
  classical
  let g (z : ℂ) := (Gamma z)⁻¹
  let f (z : ℂ) := (Gammaℂ ((n : ℂ) * z))⁻¹
  have hg : Differentiable ℂ g := differentiable_one_div_Gamma
  have hf : Differentiable ℂ f := differentiable_Gammaℂ_inv.comp (differentiable_id.const_mul _)
  have hzero {z : ℂ} (hz : g z = 0) : f z = 0 ∧ deriv g z ≠ 0 := by
    obtain ⟨m, hm⟩ := (Gamma_eq_zero_iff z).mp (inv_eq_zero.mp hz)
    subst z
    refine ⟨?_, deriv_inv_Gamma_neg_nat_ne_zero m⟩
    have h : (n : ℂ) * -(m : ℂ) = -((n * m : ℕ) : ℂ) := by push_cast; ring
    change (Gammaℂ ((n : ℂ) * -(m : ℂ)))⁻¹ = 0
    simp only [h, Gammaℂ_def, Gamma_neg_nat_eq_zero, mul_zero, inv_zero]
  let R (z : ℂ) := if g z = 0 then deriv f z / deriv g z else f z / g z
  refine ⟨R, fun z => ?_, fun z => ?_⟩
  · by_cases hz : g z = 0
    · obtain ⟨hfz, hgz⟩ := hzero hz
      have hs (h : ℂ → ℂ) (hh : Differentiable ℂ h) : Differentiable ℂ (dslope h z) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp)).mpr hh.differentiableOn)
      have hn : dslope g z z ≠ 0 := by rwa [dslope_same]
      apply (((hs f hf) z).div ((hs g hg) z) hn).congr_of_eventuallyEq
      filter_upwards [((hs g hg) z).continuousAt.eventually_ne hn] with w hw
      by_cases he : w = z
      · subst w
        simp only [R, hz, ↓reduceIte, Pi.div_apply, dslope_same]
      · have ht : w - z ≠ 0 := sub_ne_zero.mpr he
        have hgw : (w - z) * dslope g z w = g w := by
          simpa only [smul_eq_mul, hz, sub_zero] using sub_smul_dslope g z w
        have hfw : (w - z) * dslope f z w = f w := by
          simpa only [smul_eq_mul, hfz, sub_zero] using sub_smul_dslope f z w
        have hgne : g w ≠ 0 := hgw ▸ mul_ne_zero ht hw
        simp only [R, hgne, ↓reduceIte, Pi.div_apply]
        rw [← hfw, ← hgw, mul_div_mul_left _ _ ht]
    · apply ((hf z).div (hg z) hz).congr_of_eventuallyEq
      filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
      simp only [R, hw, ↓reduceIte, Pi.div_apply]
  · change R z * g z = f z
    by_cases hz : g z = 0
    · simp [hz, (hzero hz).1]
    · simpa only [R, hz, ↓reduceIte] using div_mul_cancel₀ (f z) hz

end Langlands.KazhdanPatterson
