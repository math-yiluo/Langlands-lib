import Langlands.Covering.KazhdanPatterson.KPArchShear

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

/-- Excess of the squared Hilbert–Schmidt norm over two. -/
def excess (g : G) : ℝ :=
  ‖g.val 0 0‖ ^ 2 + ‖g.val 0 1‖ ^ 2 + (‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2) - 2

theorem continuous_excess : Continuous (excess (𝕜 := 𝕜)) := by
  unfold excess
  fun_prop

theorem excess_nonneg (g : G) (hd : ‖g.val.det‖ = 1) : 0 ≤ excess g := by
  have h := norm_sub_le (g.val 0 0 * g.val 1 1) (g.val 0 1 * g.val 1 0)
  rw [← Matrix.det_fin_two, hd, norm_mul, norm_mul] at h
  unfold excess
  nlinarith [sq_nonneg (‖g.val 0 0‖ - ‖g.val 1 1‖), sq_nonneg (‖g.val 0 1‖ - ‖g.val 1 0‖)]

@[simp] theorem excess_shear (x : 𝕜) : excess (shear x) = ‖x‖ ^ 2 := by
  simp [excess, shear_val, Matrix.transvection]
  ring

private theorem gram_trace (g : G) : (g.val * star g.val).trace = ((excess g + 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
    excess, sub_add_cancel, RCLike.ofReal_add, RCLike.ofReal_pow]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))
    (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))

private theorem gram_det (g : G) : (g.val * star g.val).det = (‖g.val.det‖ : 𝕜) ^ 2 := by
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  exact RCLike.mul_conj _

private theorem conjugate_of_charpoly {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : ∃ k : U, B = k.val * A * star k.val := by
  have he := (ha.eigenvalues_eq_eigenvalues_iff hb).mpr h
  refine ⟨hb.eigenvectorUnitary * ha.eigenvectorUnitary⁻¹, ?_⟩
  change B = Unitary.conjStarAlgAut 𝕜 M (hb.eigenvectorUnitary * ha.eigenvectorUnitary⁻¹) A
  rw [Unitary.conjStarAlgAut_mul_apply]
  conv_rhs => arg -1; arg -1; rw [ha.spectral_theorem, he]
  rw [← Unitary.conjStarAlgAut_mul_apply ha.eigenvectorUnitary⁻¹, inv_mul_cancel]
  simpa using hb.spectral_theorem

theorem exists_unitary_pair {g h : G} (hd : ‖g.val.det‖ = ‖h.val.det‖) (he : excess g = excess h) :
    ∃ k l : U, h = Unitary.toUnits k * g * Unitary.toUnits l := by
  have hh (a : G) : (a.val * star a.val).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_mul, star_star]
  obtain ⟨k, hk⟩ := conjugate_of_charpoly (hh g) (hh h) (by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, gram_det, gram_det, gram_trace,
      gram_trace, hd, he])
  let a := Unitary.toUnits k * g
  have ha : h.val * star h.val = a.val * star a.val := by
    simp only [hk, a, Units.val_mul, star_mul, mul_assoc]
    rfl
  let l := a⁻¹ * h
  have hl : l.val ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [show l = a⁻¹ * h from rfl, Units.val_mul, star_mul, mul_assoc, ← mul_assoc h.val,
      ha, ← mul_assoc, ← mul_assoc, mul_assoc _ (star a.val), ← star_mul]
    simp
  refine ⟨k, ⟨l.val, hl⟩, ?_⟩
  rw [show Unitary.toUnits (⟨l.val, hl⟩ : U) = l from Units.ext rfl]
  exact (mul_inv_cancel_left a h).symm

theorem exists_shear_pair (g : G) (hd : ‖g.val.det‖ = 1) :
    ∃ k l : U, g = Unitary.toUnits k * shear (Real.sqrt (excess g) : 𝕜) * Unitary.toUnits l := by
  apply exists_unitary_pair
  · simp [hd]
  · rw [excess_shear, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (excess_nonneg g hd)]

end Langlands.KazhdanPatterson.KPArchRadial
