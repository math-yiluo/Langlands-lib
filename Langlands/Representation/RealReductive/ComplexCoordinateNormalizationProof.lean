import Langlands.Representation.RealReductive.ComplexCoordinateNormalizationStatement

open Finset

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

namespace CoordinateNormalization

variable {m : ℕ}

private def part (b : Bool) : ℂ →ₗ[ℝ] ℝ :=
  if b then Complex.imLm else Complex.reLm

private def phase (b : Bool) : ℂ := if b then Complex.I else 1

private theorem part_bound (b : Bool) (x : ℂ) : |part b x| ≤ ‖x‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private def rows (M : Matrix (Fin m) (Fin m) ℂ) (b : Fin m → Bool) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => part (b i) (M i j)

private theorem exists_rows (M : Matrix (Fin m) (Fin m) ℂ) :
    ∃ b, ‖M.det‖ ≤ (2 : ℝ)^m * |(rows M b).det| := by
  let g := fun i b j => phase b * (part b (M i j) : ℂ)
  have he : (fun i => ∑ b : Bool, g i b) = M := by
    funext i j
    simp only [Fintype.sum_bool, Pi.add_apply, g, part, phase, ite_true, Bool.false_eq_true,
      ite_false, one_mul]
    rw [add_comm, mul_comm]
    exact Complex.re_add_im _
  let D := (Matrix.detRowAlternating : (Fin m → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ).toMultilinearMap
  have hD : M.det = ∑ b : Fin m → Bool, D fun i => g i (b i) := by
    change D M = _
    rw [← MultilinearMap.map_sum D g, he]
  have hn (b : Fin m → Bool) : ‖D (fun i => g i (b i))‖ = |(rows M b).det| := by
    have hph (i : Fin m) : ‖phase (b i)‖ = 1 := by cases h : b i <;> simp [phase]
    change ‖(Matrix.of fun i j => phase (b i) *
      (Complex.ofRealHom.mapMatrix (rows M b)) i j).det‖ = _
    rw [Matrix.det_mul_column, ← RingHom.map_det, norm_mul, norm_prod]
    simp [hph, Real.norm_eq_abs]
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun b => |(rows M b).det|) univ_nonempty
  refine ⟨b, ?_⟩
  rw [hD]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m → Bool, |(rows M b).det| :=
      Finset.sum_le_sum fun i hi => (hn i).le.trans (hb i hi)
    _ = _ := by simp

private def scale (N : ℕ) (j : Fin (2*N+1)) := Real.exp ((j.val : ℝ) + 1 - N)

private theorem exists_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (h : |Real.log s| ≤ N) :
    ∃ j, s < scale N j ∧ scale N j ≤ Real.exp 1 * s := by
  let t := Real.log s + N
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ht : 0 ≤ t := by unfold t; linarith
  have hk : ⌊t⌋₊ < 2 * N + 1 := by
    apply Nat.lt_succ_of_le
    have hle : (⌊t⌋₊ : ℝ) ≤ 2 * (N : ℝ) := (Nat.floor_le ht).trans (by unfold t; linarith)
    exact_mod_cast hle
  refine ⟨⟨⌊t⌋₊, hk⟩, ?_, ?_⟩
  · change s < Real.exp ((⌊t⌋₊ : ℝ) + 1 - N)
    rw [← Real.log_lt_log_iff hs (Real.exp_pos _), Real.log_exp]
    exact lt_sub_iff_add_lt.mpr (Nat.lt_floor_add_one t)
  · change Real.exp ((⌊t⌋₊ : ℝ) + 1 - N) ≤ _
    nth_rw 1 [← Real.exp_log hs]
    rw [← Real.exp_add, Real.exp_le_exp]
    have := Nat.floor_le ht
    unfold t at *
    linarith

private def project (N : ℕ) (b : Fin m → Bool) (j : Fin m → Fin (2*N+1)) :
    (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => (scale N (j i))⁻¹ • (part (b i)).comp (LinearMap.proj i)

private theorem det_project (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℂ))
    (N : ℕ) (b : Fin m → Bool) (j : Fin m → Fin (2*N+1)) :
    (rows (Matrix.of fun i l => T (Pi.single l 1) i) b).det =
      (∏ i, scale N (j i)) * LinearMap.det ((project N b j).comp T) := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_mul_column]
  congr 1
  ext i l
  change part (b i) (T (Pi.single l 1) i) =
    scale N (j i) * ((scale N (j i))⁻¹ * part (b i) (T (Pi.single l 1) i))
  rw [scale, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

end CoordinateNormalization

open CoordinateNormalization

/-- Real projections chosen by row expansion, with logarithmically spaced scales. -/
theorem complexCoordinateNormalization : ComplexCoordinateNormalizationStatement := by
  intro m B
  let C := max ((2 : ℝ)^m * Real.exp 1 ^ m) ((2 * (2 * (B : ℝ) + 1))^m)
  refine ⟨C, by unfold C; positivity, fun n => ?_⟩
  let N := B * (n + 1)
  let J := (Fin m → Bool) × (Fin m → Fin (2*N+1))
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i => project N (e.symm i).1 (e.symm i).2, ?_, ?_⟩
  · have h : (2 : ℝ) * (2 * N + 1) ≤ 2 * (2 * (B : ℝ) + 1) * (n + 1 : ℝ) := by
      unfold N
      push_cast
      linarith
    calc
      _ = ((2 : ℝ) * (2 * N + 1))^m := by simp [J, mul_pow]
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) h m).trans (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro T y s hs hlog hy
    have hl (i : Fin m) : |Real.log (s i)| ≤ N := by simpa [N] using hlog i
    choose j hj hu using fun i => exists_scale N (s i) (hs i) (hl i)
    let M := Matrix.of fun i l => T (Pi.single l 1) i
    obtain ⟨b,hb⟩ := exists_rows M
    refine ⟨e (b,j), ?_⟩
    simp only [e.symm_apply_apply]
    constructor
    · refine (pi_norm_lt_iff zero_lt_one).mpr fun i => ?_
      change ‖(scale N (j i))⁻¹ * part (b i) (y i)‖ < 1
      have hp : 0 < scale N (j i) := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hp, inv_mul_lt_iff₀ hp, mul_one]
      exact ((part_bound _ _).trans (hy i)).trans_lt (hj i)
    · have hprod : (∏ i, scale N (j i)) ≤ Real.exp 1 ^ m * ∏ i, s i := by
        simpa [Finset.prod_mul_distrib] using
          (Finset.prod_le_prod₀ (f := fun i => scale N (j i)) (s := univ) (fun i _ => (Real.exp_pos _).le) (fun i _ => hu i))
      have hn : 0 ≤ ∏ i, scale N (j i) := prod_nonneg (fun _ _ => (Real.exp_pos _).le)
      refine hb.trans ?_
      unfold M
      rw [det_project T N b j, abs_mul, abs_of_nonneg hn]
      calc
        _ ≤ 2^m * ((Real.exp 1 ^ m * ∏ i, s i) * |LinearMap.det ((project N b j).comp T)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (by positivity)
        _ = 2^m * Real.exp 1 ^ m * |LinearMap.det ((project N b j).comp T)| * ∏ i, s i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
          (prod_nonneg fun i _ => (hs i).le)

end Langlands.RealReductive
