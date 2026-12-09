import Langlands.Representation.RealReductive.UnitaryCayleyVandermonde
import Langlands.Representation.RealReductive.UnitaryLieQuadraticRadial
import Langlands.Representation.RealReductive.UnitaryVandermondeHarmonic

/-!
# Differential identities of the linear unitary Vandermonde

Evaluation identifies the harmonic block polynomial with the linear
unitary Vandermonde up to a constant phase. Its logarithmic derivative
on separated angles is the sum of the root logarithmic derivatives.
-/

open Langlands.Shimura MvPolynomial
open scoped BigOperators Classical ContDiff

namespace Langlands.RealReductive

noncomputable section

section PolynomialEvaluation

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem contDiff_eval_real_polynomial (P : MvPolynomial σ ℝ) :
    ContDiff ℝ ∞ (fun x : σ → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℝ ∞ fun _ : σ → ℝ => c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℝ (fun _ : σ => ℝ) i)

omit [Fintype σ] in
private theorem hasDerivAt_eval_add_single (P : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun t : ℝ => eval (x + t • Pi.single i 1) P) (eval x (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (0 : ℝ) c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    let v : σ → ℝ := Pi.single i 1
    have hX : HasDerivAt (fun t : ℝ => (x + t • v) k) (v k) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
      simp only [id_eq, one_mul] at h
      exact h
    have h := hp.mul hX
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, zero_smul, add_zero] at *
    have he : eval x ((Pi.single i 1 : σ → MvPolynomial σ ℝ) k) = (Pi.single i 1 : σ → ℝ) k := by
      by_cases hik : k = i <;> simp [hik]
    rw [he]
    simpa only [add_comm, mul_comm] using! h

theorem fderiv_eval_real_polynomial_apply_single (P : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) :
    fderiv ℝ (fun y : σ → ℝ => eval y P) x (Pi.single i 1) = eval x (pderiv i P) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i 1) (Pi.single i 1 : σ → ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : σ → ℝ)).const_add x
  have h := ((contDiff_eval_real_polynomial P).differentiable (by simp) x).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact h.unique (hasDerivAt_eval_add_single P x i)

theorem iteratedFDeriv_two_eval_real_polynomial_single (P : MvPolynomial σ ℝ)
    (x : σ → ℝ) (i : σ) :
    iteratedFDeriv ℝ 2 (fun y : σ → ℝ => eval y P) x (fun _ => Pi.single i 1) =
      eval x (pderiv i (pderiv i P)) := by
  have hd := (contDiff_eval_real_polynomial P).differentiable_iteratedFDeriv
    (by norm_num : (1 : ℕ∞ω) < ∞) x
  have h := hd.iteratedFDeriv_succ_apply_left' (m := fun _ => Pi.single i 1)
  have hfun : (fun y : σ → ℝ =>
      iteratedFDeriv ℝ 1 (fun z : σ → ℝ => eval z P) y (fun _ => Pi.single i 1)) =
        fun y => eval y (pderiv i P) := by
    funext y
    rw [iteratedFDeriv_one_apply]
    exact fderiv_eval_real_polynomial_apply_single P y i
  change iteratedFDeriv ℝ 2 (fun y : σ → ℝ => eval y P) x (fun _ => Pi.single i 1) =
    fderiv ℝ (fun y : σ → ℝ =>
      iteratedFDeriv ℝ 1 (fun z : σ → ℝ => eval z P) y (fun _ => Pi.single i 1)) x (Pi.single i 1)
    at h
  rw [hfun] at h
  exact h.trans (fderiv_eval_real_polynomial_apply_single _ _ _)

end PolynomialEvaluation

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "Roots" => ι × Fin n × Fin n

/-- The real Vandermonde polynomial in the same coordinate indexing
as the unitary angle space. -/
def unitaryLieVandermondePolynomial : MvPolynomial (ι × Fin n) ℝ :=
  rename (Equiv.sigmaEquivProd ι (Fin n)) (unitaryBlockVandermondePolynomial (fun _ : ι => n))

theorem cartanPolynomialLaplacian_unitaryLieVandermondePolynomial :
    cartanPolynomialLaplacian (unitaryLieVandermondePolynomial (ι := ι) (n := n)) = 0 := by
  let e := Equiv.sigmaEquivProd ι (Fin n)
  let P := unitaryBlockVandermondePolynomial (fun _ : ι => n)
  have h : (∑ k : ι × Fin n, pderiv k (pderiv k (rename e P))) = 0 := by
    rw [← Equiv.sum_comp e (fun k => pderiv k (pderiv k (rename e P)))]
    simp only [pderiv_rename e.injective, ← map_sum]
    exact (congrArg (rename e) (cartanPolynomialLaplacian_unitaryBlockVandermondePolynomial
      (fun _ : ι => n))).trans (map_zero _)
  exact h

private def vandermondePhase : ℂ :=
  ∏ _i : ι, ∏ a : Fin n, ∏ b : Fin n, if a < b then Complex.I else 1

private theorem unitaryLieVandermonde_eq_phase_mul (θ : Angles) :
    unitaryLieVandermonde θ =
      vandermondePhase (ι := ι) (n := n) * (eval θ unitaryLieVandermondePolynomial : ℝ) := by
  rw [unitaryLieVandermonde, vandermondePhase, unitaryLieVandermondePolynomial, eval_rename,
    unitaryBlockVandermondePolynomial_eq_prod]
  simp only [map_prod, Complex.ofReal_prod]
  simp_rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ =>
    Finset.prod_congr rfl fun _ _ => by split_ifs <;> simp [mul_comm]

/-- The linear unitary Vandermonde is harmonic in the angular Laplacian. -/
theorem unitaryAngleLaplacian_unitaryLieVandermonde (θ : Angles) :
    unitaryAngleLaplacian unitaryLieVandermonde θ = 0 := by
  let P := unitaryLieVandermondePolynomial (ι := ι) (n := n)
  let L : ℝ →L[ℝ] ℂ := vandermondePhase (ι := ι) (n := n) • Complex.ofRealCLM
  have h : unitaryLieVandermonde = L ∘ (fun y => eval y P) :=
    funext (unitaryLieVandermonde_eq_phase_mul (ι := ι) (n := n))
  rw [h, unitaryAngleLaplacian, L.iteratedFDeriv_comp_left
    (contDiff_eval_real_polynomial P).contDiffAt (by norm_num : (2 : ℕ∞ω) ≤ ∞)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  calc
    _ = ∑ k : ι × Fin n, L (eval θ (pderiv k (pderiv k P))) := by
      exact Finset.sum_congr rfl fun k _ =>
        congrArg L (iteratedFDeriv_two_eval_real_polynomial_single P θ k)
    _ = L (eval θ (cartanPolynomialLaplacian P)) := by rw [cartanPolynomialLaplacian, map_sum, map_sum]
    _ = _ := by
      change L (eval θ (cartanPolynomialLaplacian unitaryLieVandermondePolynomial)) = 0
      rw [cartanPolynomialLaplacian_unitaryLieVandermondePolynomial, map_zero, map_zero]

/-- On the regular set the first derivative of the Vandermonde is its
value times the sum of the differentiated root gaps divided by those gaps. -/
theorem fderiv_unitaryLieVandermonde_apply (θ v : Angles)
    (hθ : ∀ i, Function.Injective fun k => θ (i, k)) :
    fderiv ℝ unitaryLieVandermonde θ v =
      ∑ r ∈ collisionRoots ι n (0 : Angles),
        ((v (r.1, r.2.1) - v (r.1, r.2.2)) / (θ (r.1, r.2.1) - θ (r.1, r.2.2))) •
          unitaryLieVandermonde θ := by
  let R := collisionRoots ι n (0 : Angles)
  let L (r : Roots) : Angles →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (r.1, r.2.1) : Angles →L[ℝ] ℝ) -
      ContinuousLinearMap.proj (r.1, r.2.2)))
  have hL (r : Roots) (x : Angles) :
      L r x = ((x (r.1, r.2.1) - x (r.1, r.2.2) : ℝ) : ℂ) * Complex.I := by
    simp [L, smul_eq_mul, mul_comm]
  have hprod : unitaryLieVandermonde = fun x : Angles => ∏ r ∈ R, L r x := by
    funext x
    simp only [unitaryLieVandermonde, R, collisionRoots, Pi.zero_apply, and_true,
      Finset.prod_filter, Fintype.prod_prod_type, hL]
  have hd : HasFDerivAt unitaryLieVandermonde
      (∑ r ∈ R, (∏ j ∈ R.erase r, L j θ) • L r) θ := by
    rw [hprod]
    exact HasFDerivAt.finsetProd fun r _ => (L r).hasFDerivAt
  rw [hd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r.2.1 < r.2.2 := (Finset.mem_filter.mp hr).2.1
  have hne : θ (r.1, r.2.1) - θ (r.1, r.2.2) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hrlt.ne (hθ r.1 he))
  have hθprod : unitaryLieVandermonde θ = L r θ * ∏ j ∈ R.erase r, L j θ :=
    (congrFun hprod θ).trans (Finset.mul_prod_erase R (fun j => L j θ) hr).symm
  rw [hθprod, smul_apply, smul_eq_mul, hL, hL, Complex.real_smul, Complex.ofReal_div]
  let a : ℂ := (v (r.1, r.2.1) - v (r.1, r.2.2) : ℝ)
  let b : ℂ := (θ (r.1, r.2.1) - θ (r.1, r.2.2) : ℝ)
  calc
    _ = ((a / b) * b) * Complex.I * ∏ j ∈ R.erase r, L j θ := by
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hne : b ≠ 0)]
      ring
    _ = _ := by
      change (a / b * b) * Complex.I * (∏ j ∈ R.erase r, L j θ) =
        a / b * (b * Complex.I * ∏ j ∈ R.erase r, L j θ)
      ring

end

end Langlands.RealReductive
