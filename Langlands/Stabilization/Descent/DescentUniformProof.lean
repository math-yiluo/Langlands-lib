import Langlands.Stabilization.Descent.DescentUniform

/-! # Uniform evaluation and cancellation of the local index -/

namespace Langlands.Stabilization.Descent

open DescentUniform Filter

private lemma cancel_component_index {C c r : ℝ} (m : Volume) (hr : r ≠ 0)
    (he : r = C⁻¹ * m.τ * (m.G.index : ℝ)⁻¹ * m.GV.index * (ZLattice.covolume m.lattice m.μ)⁻¹)
    (hc : c = (m.GV.index : ℝ)⁻¹) : C * c * r = m.mass := by
  have hC : C ≠ 0 := fun h => hr (by simp [he, h])
  have hV : (m.GV.index : ℝ) ≠ 0 := fun h => hr (by simp [he, h])
  rw [he, hc]
  calc
    _ = (C * C⁻¹) * ((m.GV.index : ℝ) * (m.GV.index : ℝ)⁻¹) * m.mass := by
      unfold Volume.mass
      ring
    _ = _ := by rw [mul_inv_cancel₀ hC, mul_inv_cancel₀ hV, one_mul, one_mul]

theorem descentUniform : DescentUniformStatement := by
  intro F _ _ V T _ B D _ U _ _ R m C c hfirst hratio hc
  have h : ∀ᶠ W in atTop, ∀ t, (R t).transfer =
      ((Nat.card (R t).P : ℂ) / Nat.card (D t)) •
        descentAverage (fun d => ((R t).L W d).summand) := eventually_all.mpr hfirst
  filter_upwards [eventually_ge_atTop V, h] with W hV hW
  refine ⟨hV, fun t => ?_⟩
  let r : ℝ := (Nat.card (R t).P : ℝ) / Nat.card (D t)
  have eq := hW t
  rw [show (Nat.card (R t).P : ℂ) / Nat.card (D t) = (r : ℂ) by simp [r]] at eq
  constructor
  · rw [eq, descentAverage, Finset.smul_sum, Finset.smul_sum (r := (↑(C⁻¹) : ℂ))]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_smul (↑(C⁻¹) : ℂ), ← Complex.ofReal_mul, show r = _ from hratio t d]
    simp only [mul_assoc]
  · intro S
    rw [eq, map_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, descentAverage,
      map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    let : Nonempty (D t) := ⟨d⟩
    have hr : r ≠ 0 := div_ne_zero (by exact_mod_cast (Nat.card_pos (α := (R t).P)).ne')
      (by exact_mod_cast (Nat.card_pos (α := D t)).ne')
    rw [cancel_component_index (m t d) hr (hratio t d) (hc t d), map_smul, smul_eq_mul, map_sum]
    simp only [Row.weight, Row.test, DescentAuxiliary.summand, map_smul, smul_eq_mul]

end Langlands.Stabilization.Descent
