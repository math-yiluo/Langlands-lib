import Langlands.Covering.KazhdanPatterson.KPArchRadialTransfer

/-! # Smooth change of excess by a Hermitian representative -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
open Real Set

private theorem gram_trace_excess (g : G) :
    (g.val * star g.val).trace = ((excess g + 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
    excess, sub_add_cancel, RCLike.ofReal_add, RCLike.ofReal_pow]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))
    (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))

private theorem gram_det_one (g : G) :
    ((project g).val * star (project g).val).det = 1 := by
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  exact (RCLike.mul_conj _).trans (by rw [norm_det_project, RCLike.ofReal_one, one_pow])

private theorem det_affine (u v : ℝ) (A : M) :
    (u • (1 : M) + v • A).det = (u : 𝕜) ^ 2 + u * (v : 𝕜) * A.trace + (v : 𝕜) ^ 2 * A.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  ring

private theorem trace_square (A : M) : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def gramV (b r : ℝ) := b / √(r + 4)
private def gramU (b r : ℝ) := (√(b ^ 2 * r + 4) - gramV b r * (r + 2)) / 2

private theorem gram_coeff (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    gramU b r ^ 2 + gramU b r * gramV b r * (r + 2) + gramV b r ^ 2 = 1 := by
  have hv : gramV b r ^ 2 * (r + 4) = b ^ 2 := by
    rw [gramV, div_pow, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  unfold gramU
  linear_combination (sq_sqrt (by positivity : 0 ≤ b ^ 2 * r + 4)) / 4 - r / 4 * hv

private def gramMatrix (b : ℝ) (g : G) : M :=
  gramU b (excess (project g)) • (1 : M) +
    gramV b (excess (project g)) • ((project g).val * star (project g).val)

private theorem det_gramMatrix (b : ℝ) (g : G) : (gramMatrix b g).det = 1 := by
  rw [gramMatrix, det_affine, gram_trace_excess, gram_det_one, mul_one]
  have he := congrArg (fun x : ℝ => (x : 𝕜)) (gram_coeff b (excess_nonneg _ (norm_det_project g)))
  simpa only [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_one]
    using he

private theorem trace_gramMatrix (b : ℝ) (g : G) :
    (gramMatrix b g).trace = (√(b ^ 2 * excess (project g) + 4) : 𝕜) := by
  rw [gramMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, gram_trace_excess, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, gramU]
  push_cast
  ring

/-- A determinant-one Hermitian representative with the excess of `project g`
multiplied by `b²`. The formula uses no choice of eigenvectors. -/
def gramLift (b : ℝ) (g : G) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (gramMatrix b g) ((det_gramMatrix b g).trans_ne one_ne_zero)

@[simp] theorem det_gramLift (b : ℝ) (g : G) : (gramLift b g).val.det = 1 :=
  det_gramMatrix b g

@[simp] theorem project_gramLift (b : ℝ) (g : G) : project (gramLift b g) = gramLift b g :=
  project_eq_self (by simp)

@[simp] theorem excess_gramLift (b : ℝ) (g : G) :
    excess (gramLift b g) = b ^ 2 * excess (project g) := by
  have hh : star (gramMatrix b g) = gramMatrix b g := by simp [gramMatrix, star_smul]
  have hn := excess_nonneg _ (norm_det_project g)
  suffices excess (gramLift b g) + 2 = b ^ 2 * excess (project g) + 2 by exact add_right_cancel this
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← gram_trace_excess]
  change (gramMatrix b g * star (gramMatrix b g)).trace = _
  rw [hh, trace_square, trace_gramMatrix, det_gramMatrix, ← RCLike.ofReal_pow,
    sq_sqrt (by positivity)]
  push_cast
  ring

theorem smooth_excess : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (excess (𝕜 := 𝕜)) := by
  have h (i j : Fin 2) : ContDiff ℝ ∞ (fun x : M => ‖x i j‖ ^ 2) :=
    (Matrix.entryLinearMap ℝ 𝕜 i j).toContinuousLinearMap.contDiff.norm_sq (𝕜 := 𝕜)
  exact ((((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))).sub
    (contDiff_const (c := (2 : ℝ)))).contMDiff.comp Units.contMDiff_val

private theorem smooth_gram_coeff {b : G → ℝ} (hb : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (fun g => gramU (b g) (excess (project g))) ∧
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (fun g => gramV (b g) (excess (project g))) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2}
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gramV p.1 p.2) S := by
    have hpos : ∀ p ∈ S, 0 < p.2 + 4 := fun p hp => add_pos_of_nonneg_of_pos hp (by norm_num)
    exact contDiffOn_fst.div ((contDiffOn_snd.add contDiffOn_const).sqrt
      (fun p hp => (hpos p hp).ne')) (fun p hp => (sqrt_pos.2 (hpos p hp)).ne')
  have hU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gramU p.1 p.2) S := by
    have hpos : ∀ p ∈ S, 0 < p.1 ^ 2 * p.2 + 4 := by
      intro p hp
      change 0 ≤ p.2 at hp
      positivity
    exact (((((contDiffOn_fst.pow 2).mul contDiffOn_snd).add contDiffOn_const).sqrt
      (fun p hp => (hpos p hp).ne')).sub (hV.mul (contDiffOn_snd.add contDiffOn_const))).div_const 2
  have hp := hb.prodMk_space (smooth_excess.comp smooth_project)
  exact ⟨hU.contMDiffOn.comp_contMDiff hp (fun g => excess_nonneg _ (norm_det_project g)),
    hV.contMDiffOn.comp_contMDiff hp (fun g => excess_nonneg _ (norm_det_project g))⟩

theorem smooth_gramLift {b : G → ℝ} (hb : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (fun g => gramLift (b g) g) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hs : ContDiff ℝ ∞ (fun x : M => star x) := (starL' ℝ : M ≃L[ℝ] M).contDiff
  have hg : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (fun g : G => (project g).val * star (project g).val) :=
    (contDiff_id.mul hs).contMDiff.comp (Units.contMDiff_val.comp smooth_project)
  obtain ⟨hu, hv⟩ := smooth_gram_coeff hb
  exact (hu.smul (contMDiff_const (c := (1 : M)))).add (hv.smul hg)

end Langlands.KazhdanPatterson.KPArchRadial
