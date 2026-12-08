import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Langlands.Representation.Archimedean.ComplexJacquetTorus
import Langlands.Representation.Archimedean.TrigonometricDerivativeBound
import Langlands.Representation.Archimedean.UnitaryConvolutionDegree
import Mathlib.Analysis.Matrix.Spectrum

/-! # Lipschitz bounds for the unitary polynomial degree filtration -/

noncomputable section

open Filter NormedSpace Set
open scoped Matrix.Norms.L2Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.UnitaryFinitePolynomial

open Langlands.LinearLieGroup RealBlockFourierFinite

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

private theorem eventually_norm_le_twice_exp_sub_one :
    ∀ᶠ X : M n in 𝓝 0, ‖X‖ ≤ 2 * ‖exp X - 1‖ := by
  have hd := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M n)).isLittleO.def (c := 1 / 2)
    (by norm_num)
  have hbound : ∀ᶠ X : M n in 𝓝 0, ‖exp X - 1 - X‖ ≤ (1 / 2 : ℝ) * ‖X‖ := by
    simpa only [exp_zero, one_apply_eq_self, sub_zero] using hd
  filter_upwards [hbound] with X hX
  have h : ‖X‖ ≤ ‖exp X - 1‖ + (1 / 2 : ℝ) * ‖X‖ := calc
    ‖X‖ = ‖(exp X - 1) - ((exp X - 1) - X)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖exp X - 1‖ + ‖exp X - 1 - X‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hX
  linarith

private theorem exists_local_skew_log (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : U n, ‖k.val - 1‖ < r →
      ∃ X : M n, star X = -X ∧ exp X = k.val ∧ ‖X‖ ≤ 2 * ‖k.val - 1‖ := by
  let e := expPartialHomeomorph (M n)
  have hzero : (0 : M n) ∈ e.source := zero_mem_expPartialHomeomorph_source (M n)
  have hone : (1 : M n) ∈ e.target := one_mem_expPartialHomeomorph_target (M n)
  have hsource : e.source ∈ 𝓝 (0 : M n) := e.open_source.mem_nhds hzero
  have htarget : e.target ∈ 𝓝 (1 : M n) := e.open_target.mem_nhds hone
  have hstar : Tendsto (star : M n → M n) (𝓝 0) (𝓝 0) := by
    simpa only [star_zero] using (continuous_star.tendsto (0 : M n))
  have hneg : Tendsto (fun X : M n => -X) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : M n))
  have hl : Tendsto e.symm (𝓝 1) (𝓝 (0 : M n)) := by
    simpa only [expPartialHomeomorph_symm_one, e] using (e.continuousAt_symm hone).tendsto
  have hnear : ∀ᶠ k : M n in 𝓝 1, k ∈ e.target ∧ star (e.symm k) ∈ e.source ∧
      -e.symm k ∈ e.source ∧ ‖e.symm k‖ ≤ 2 * ‖exp (e.symm k) - 1‖ := by
    filter_upwards [htarget, (hstar.comp hl).eventually hsource,
      (hneg.comp hl).eventually hsource, hl.eventually eventually_norm_le_twice_exp_sub_one]
      with k hkt hks hkn hkb
    exact ⟨hkt, hks, hkn, hkb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, fun k hk => ?_⟩
  obtain ⟨hkt, hks, hkn, hkb⟩ := hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hk)
  let X := e.symm k.val
  have hX : exp X = k.val := e.right_inv hkt
  refine ⟨X, ?_, hX, by simpa only [X, hX] using hkb⟩
  have hinv : k.val * exp (-X) = 1 := by
    rw [← hX, ← exp_add_of_commute' (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, exp_zero]
  have hkstar : star k.val = exp (-X) := calc
    star k.val = star k.val * (k.val * exp (-X)) := by rw [hinv, mul_one]
    _ = (star k.val * k.val) * exp (-X) := by rw [mul_assoc]
    _ = exp (-X) := by rw [Unitary.star_mul_self_of_mem k.prop, one_mul]
  apply e.injOn hks hkn
  change exp (star X) = exp (-X)
  rw [← star_exp, hX, hkstar]

private theorem comp_mem_trigPoly {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N)
    (γ : ℝ → U n) (hγ : ∀ a, (fun t => coord n a (γ t)) ∈ trigPoly 1) :
    (fun t => f (γ t)) ∈ trigPoly N := by
  let A : (U n → ℂ) →ₐ[ℂ] (ℝ → ℂ) :=
    AlgHom.pi fun t => Pi.evalAlgHom ℂ (fun _ : U n => ℂ) (γ t)
  have hlinear : (linearSpan n).map A.toLinearMap ≤ trigPoly 1 := by
    rw [linearSpan, Submodule.map_sup, Submodule.map_one, Submodule.map_span]
    refine sup_le (Submodule.one_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · exact trigPoly_mono zero_le_one (const_mem_trigPoly 1)
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact hγ a
  have hmap : (degreeLE n N).map A.toLinearMap ≤ trigPoly N := by
    rw [degreeLE, Submodule.map_pow]
    exact (pow_le_pow_left' hlinear N).trans (RealOrthogonalUncertainty.trigPoly_one_pow_le N)
  exact hmap ⟨f, hf, rfl⟩

private def phaseDiag (θ : Fin n → ℝ) : U n :=
  skewExp (diagI θ) (star_diagI θ)

private theorem phaseDiag_val (θ : Fin n → ℝ) :
    (phaseDiag θ).val = Matrix.diagonal (fun j => expMode 1 (θ j)) := by
  rw [phaseDiag, coe_skewExp, exp_diagI]
  simp only [expMode, Int.cast_one, one_mul]

private theorem phaseDiag_zero : phaseDiag (fun _ : Fin n => (0 : ℝ)) = 1 := by
  apply Subtype.ext
  simp [phaseDiag_val, expMode, Matrix.diagonal_one]

private theorem star_expMode_one (t : ℝ) : star (expMode 1 t) = expMode (-1) t := by
  simp [expMode, ← Complex.exp_conj, mul_neg, neg_mul]

private theorem update_phase_mem_trigPoly {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N)
    (k : U n) (θ : Fin n → ℝ) (i : Fin n) :
    (fun t => f (k * phaseDiag (Function.update θ i t))) ∈ trigPoly N := by
  apply comp_mem_trigPoly hf
  rintro (ij | ij)
  · simp only [coord_inl_apply, Submonoid.coe_mul, phaseDiag_val, Matrix.mul_diagonal]
    by_cases h : ij.2 = i
    · simp only [h, Function.update_self]
      exact Submodule.smul_mem _ _ (expMode_mem_trigPoly (k := 1) (by simp))
    · simp only [Function.update_of_ne h]
      exact trigPoly_mono zero_le_one (const_mem_trigPoly _)
  · simp only [coord_inr_apply, Submonoid.coe_mul, phaseDiag_val, Matrix.mul_diagonal, star_mul',
      star_expMode_one]
    by_cases h : ij.2 = i
    · simp only [h, Function.update_self]
      exact Submodule.smul_mem _ _ (expMode_mem_trigPoly (k := -1) (by simp))
    · simp only [Function.update_of_ne h]
      exact trigPoly_mono zero_le_one (const_mem_trigPoly _)

private theorem norm_sub_phaseDiag_le {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N)
    {A : ℝ} (hA : 0 ≤ A) (hnorm : ∀ k, ‖f k‖ ≤ A)
    (k : U n) (θ : Fin n → ℝ) :
    ‖f (k * phaseDiag θ) - f k‖ ≤ (2 * (N : ℝ) + 1) * (N : ℝ) * A * ∑ i, |θ i| := by
  classical
  let D := (2 * (N : ℝ) + 1) * (N : ℝ) * A
  let angles (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then θ j else 0
  have h (s : Finset (Fin n)) :
      ‖f (k * phaseDiag (angles s)) - f k‖ ≤ D * ∑ i ∈ s, |θ i| := by
    induction s using Finset.induction_on with
    | empty => simp [angles, phaseDiag_zero]
    | @insert i s hi ih =>
      let g (t : ℝ) := f (k * phaseDiag (Function.update (angles s) i t))
      choose a ha hab using trigonometricDerivativeBound N g A hA
        (update_phase_mem_trigPoly hf k (angles s) i) (fun _ => hnorm _)
      have hdiff : ‖g (θ i) - g 0‖ ≤ D * |θ i| := by
        simpa only [sub_zero, Real.norm_eq_abs] using
          (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
            (fun t _ => (ha t).differentiableAt)
            (fun t _ => by rw [(ha t).deriv]; exact hab t) (mem_univ 0) (mem_univ (θ i))
      have hfull : Function.update (angles s) i (θ i) = angles (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [angles]
        · simp [angles, hj]
      have hzero : Function.update (angles s) i 0 = angles s :=
        Function.update_eq_self_iff.mpr (by simp [angles, hi])
      change ‖f (k * phaseDiag (Function.update (angles s) i (θ i))) -
        f (k * phaseDiag (Function.update (angles s) i 0))‖ ≤ _ at hdiff
      rw [hfull, hzero] at hdiff
      rw [Finset.sum_insert hi, mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (k * phaseDiag (angles s))) _).trans
        (add_le_add hdiff ih)
  simpa only [angles, Finset.mem_univ, ite_true, D] using h Finset.univ

private theorem exists_skew_diagonalization (X : M n) (hX : star X = -X) :
    ∃ (u : U n) (θ : Fin n → ℝ),
      X = u.val * diagI θ * (u⁻¹ : U n).val ∧ ∀ i, |θ i| ≤ ‖X‖ := by
  let H : M n := (-Complex.I) • X
  have hH : H.IsHermitian := by
    change star H = H
    simp [H, star_smul, hX]
  let u := hH.eigenvectorUnitary
  let θ := hH.eigenvalues
  have hscale : Complex.I • H = X := by
    change Complex.I • ((-Complex.I) • X) = X
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hdiag : Complex.I • Matrix.diagonal (RCLike.ofReal ∘ θ : Fin n → ℂ) = diagI θ := by
    rw [← Matrix.diagonal_smul, diagI]
    congr 1
    funext j
    change Complex.I * (θ j : ℂ) = (θ j : ℂ) * Complex.I
    exact mul_comm _ _
  have heq : X = u.val * diagI θ * (u⁻¹ : U n).val := by
    rw [← hscale, hH.spectral_theorem, ← map_smul, hdiag]
    rfl
  refine ⟨u, θ, heq, fun i => ?_⟩
  rw [heq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, diagI,
    Matrix.l2_opNorm_diagonal]
  have hb := norm_le_pi_norm (fun j => (θ j : ℂ) * Complex.I) i
  simpa [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs] using hb

private theorem norm_sub_exp_le {N : ℕ} {f : C(U n, ℂ)} (hf : (f : U n → ℂ) ∈ degreeLE n N)
    (x : U n) (X : M n) (hX : star X = -X) :
    ‖f (x * skewExp X hX) - f x‖ ≤ (2 * (N : ℝ) + 1) * (N : ℝ) * ‖f‖ * (n * ‖X‖) := by
  obtain ⟨u, θ, hdiag, hθ⟩ := exists_skew_diagonalization X hX
  have he : skewExp X hX = u * phaseDiag θ * u⁻¹ := by
    apply Subtype.ext
    change exp X = u.val * exp (diagI θ) * (u⁻¹ : U n).val
    let c := Unitary.conjStarAlgAut ℝ (M n) u
    have hc : Continuous c := by
      change Continuous (fun Y : M n => u.val * Y * (u⁻¹ : U n).val)
      fun_prop
    rw [hdiag]
    exact (map_exp_of_mem_ball (𝕂 := ℝ) c hc (diagI θ)
      ((expSeries_radius_eq_top ℝ (M n)).symm ▸ edist_lt_top _ _)).symm
  have h := norm_sub_phaseDiag_le (right_mem_degreeLE hf u⁻¹) (norm_nonneg f)
    (fun k => f.norm_coe_le_norm (k * u⁻¹)) (x * u) θ
  have hsum : ∑ i, |θ i| ≤ n * ‖X‖ := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hθ i)
  have hfactor : 0 ≤ (2 * (N : ℝ) + 1) * (N : ℝ) * ‖f‖ := by positivity
  simpa only [he, mul_assoc, mul_inv_cancel, mul_one] using
    h.trans (mul_le_mul_of_nonneg_left hsum hfactor)

/-- In the matrix operator norm, the unitary polynomial Lipschitz constant is bounded
by the supremum norm times a quadratic polynomial in the degree. -/
def UnitaryPolynomialLipschitzStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : C(U n, ℂ)),
    f ∈ continuousDegree n N → ∀ x y : U n,
      ‖f y - f x‖ ≤ C * (1 + (N : ℝ)) ^ 2 * ‖f‖ * ‖y.val - x.val‖

theorem unitaryPolynomialLipschitz : UnitaryPolynomialLipschitzStatement := by
  intro n
  obtain ⟨r, hr, hlog⟩ := exists_local_skew_log n
  let C := max (4 * (n : ℝ)) (2 / r)
  have hC : 0 < C := (div_pos two_pos hr).trans_le (le_max_right _ _)
  refine ⟨C, hC, fun N f hf x y => ?_⟩
  let d := ‖y.val - x.val‖
  have hdist : ‖(x⁻¹ * y).val - 1‖ = d := by
    rw [show (x⁻¹ * y).val - 1 = (x⁻¹ : U n).val * (y.val - x.val) by
      rw [mul_sub, ← Submonoid.coe_mul, ← Submonoid.coe_mul, inv_mul_cancel,
        OneMemClass.coe_one], CStarRing.norm_coe_unitary_mul]
  by_cases hd : d < r
  · obtain ⟨X, hX, hExp, hnorm⟩ := hlog (x⁻¹ * y) (by rwa [hdist])
    have he : skewExp X hX = x⁻¹ * y := Subtype.ext hExp
    have h := norm_sub_exp_le (mem_continuousDegree.mp hf) x X hX
    rw [he, mul_inv_cancel_left] at h
    have hN : (2 * (N : ℝ) + 1) * (N : ℝ) ≤ 2 * (1 + (N : ℝ)) ^ 2 := by
      nlinarith
    calc
      _ ≤ (2 * (N : ℝ) + 1) * (N : ℝ) * ‖f‖ * (n * ‖X‖) := h
      _ ≤ (2 * (1 + (N : ℝ)) ^ 2) * ‖f‖ * (n * (2 * d)) := by
        rw [hdist] at hnorm
        gcongr
      _ = (4 * (n : ℝ)) * (1 + (N : ℝ)) ^ 2 * ‖f‖ * d := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hN : 1 ≤ (1 + (N : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]
    have hfar : 2 ≤ 2 / r * d := by
      have := le_of_not_gt hd
      calc
        2 = 2 / r * r := by field_simp
        _ ≤ _ := by gcongr
    calc
      _ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by linarith [f.norm_coe_le_norm x, f.norm_coe_le_norm y]
      _ ≤ (2 / r * d) * ‖f‖ := mul_le_mul_of_nonneg_right hfar (norm_nonneg f)
      _ = (2 / r) * 1 * ‖f‖ * d := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Langlands.Archimedean.UnitaryFinitePolynomial
