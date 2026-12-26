import Langlands.Endoscopy.Tempered.HomogeneousRayStatement

/-! # Square dilation of a homogeneous frame -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

namespace HomogeneousRay

variable {F : Type*} [NontriviallyNormedField F] {J : Type*}

private def scale (u : Fˣ) (k : J → ℕ) : (J → F) ≃ₗ[F] (J → F) where
  toFun b j := (u : F) ^ k j * b j
  invFun b j := (↑u⁻¹ : F) ^ k j * b j
  map_add' b c := by ext; simp [mul_add]
  map_smul' r b := by ext; simp [mul_left_comm]
  left_inv b := by ext; simp only [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  right_inv b := by ext; simp only [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

private theorem det_scale [Fintype J] (u : Fˣ) (k : J → ℕ) :
    LinearEquiv.det (scale u k) = u ^ (∑ j, k j) := by
  classical
  have h : LinearMap.toMatrix' (scale u k).toLinearMap =
      Matrix.diagonal (fun j => (u : F) ^ k j) := by
    ext a b
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change (u : F) ^ k a * (Pi.single b 1 : J → F) a = _
    by_cases hab : a = b <;> simp [hab]
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', h, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, Units.val_pow_eq_pow_val]

private theorem bound [Fintype J] (u : Fˣ) (hu : ‖(u : F)‖ ≤ 1) (k : J → ℕ) (v : J → F) :
    ‖scale u k v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖(u : F) ^ k j * v j‖ ≤ _
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
    (norm_le_pi_norm v j)

end HomogeneousRay
open HomogeneousRay

theorem homogeneousRay : HomogeneousRayStatement := by
  intro F _ G _ Y _ _ _ _ J _ A _ X s χ c C k hs hχ hginv hscale hX hcov hC hdeg
  have ht : Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
  have hlim (x : Y) : Tendsto (fun n : ℕ => χ ((s ^ 2) ^ n • x)) atTop (𝓝 (χ 0)) := by
    apply (hχ.tendsto 0).comp
    simpa only [Units.smul_def, Units.val_pow_eq_pow_val, zero_smul] using ht.smul_const x
  constructor
  · rintro x ⟨g, hg⟩
    have he : χ ((s ^ 2) • x) = χ x := by
      have h := hscale (s ^ 2) _ _ (hginv g x)
      rwa [hg, eq_comm] at h
    have hconst (n : ℕ) : χ ((s ^ 2) ^ n • x) = χ x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact (hscale _ _ _ ih).trans he
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall fun n => (hconst n).symm))
      (hlim x)
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun n => χ ((s ^ 2) ^ n • X a), fun n => scale ((s ^ 2) ^ n) k, hlim _,
      fun n j => hscale _ _ _ ((hX j).trans (hX a).symm), ?_, ?_, ?_, ?_⟩
    · intro n y hy
      have h := hscale ((s ^ 2) ^ n)⁻¹ _ _ hy
      rw [inv_smul_smul, hX] at h
      obtain ⟨j, g, hg⟩ := hcov _ h
      exact ⟨j, g, by rw [hg, smul_inv_smul]⟩
    · intro n w g v
      rw [hdeg, hC, smul_inv_smul]
      rfl
    · intro V hV
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨Metric.ball 0 r, Metric.ball_mem_nhds _ hr, .of_forall fun n => ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      apply hsub
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      refine lt_of_le_of_lt (bound _ ?_ k v) hv
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_pow, norm_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hs.le)
    · intro n
      rw [det_scale, ← Finset.mul_sum, pow_mul, pow_right_comm]

end Langlands.Endoscopy.Tempered
