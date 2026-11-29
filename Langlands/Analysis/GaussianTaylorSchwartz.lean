import Langlands.Analysis.Complex.PolynomialGaussianFourier
import Langlands.Global.RankinSelberg.SchwartzCompleteness
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! # Taylor approximation in Schwartz space with a Gaussian multiplier -/

noncomputable section

open Filter MeasureTheory Set MvPolynomial
open scoped ContDiff SchwartzMap Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.GaussianTaylorSchwartz

open PolynomialGaussianFourier (gaussian gaussianSchwartz gaussianSchwartz_apply)
open Langlands.Global.RankinSelbergGlobal.ComplexGodementGaussianPolynomial (eval_hasTemperateGrowth)
open Langlands.Global.RankinSelbergGlobal.SchwartzMajorant (tendsto_schwartz_sum)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Poly" => MvPolynomial (Fin d) ℂ

/-- Polynomial times a radial Gaussian on Euclidean coordinates. -/
def IsPolynomialGaussian (b : ℝ) (Φ : 𝓢(E, ℂ)) : Prop :=
  ∃ p : Poly, ∀ x : E, Φ x = eval (fun i => (x i : ℂ)) p * gaussian b x

private theorem weightedGaussianDerivativeBound (b : ℝ) (hb : 0 < b) (u : ℝ) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      (‖x‖ ^ k * ‖iteratedFDeriv ℝ j (gaussianSchwartz b hb : E → ℂ) x‖) *
        Real.exp (u * ‖x‖) ≤ C := by
  let Q : E → ℝ := fun x => -(b * ‖x‖ ^ 2)
  have hQ : Q.HasTemperateGrowth := by
    dsimp only [Q]
    fun_prop
  obtain ⟨l, A, _, hA⟩ := hQ.norm_iteratedFDeriv_le_uniform j
  let B := max 1 A
  let p := k + l * j
  let G : 𝓢(E, ℂ) := gaussianSchwartz (b / 2) (by positivity)
  let D : ℝ := 2 ^ p * (Finset.Iic (p, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  have hD : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨(j.factorial : ℝ) * B ^ j * Real.exp (u ^ 2 / (2 * b)) * D, by positivity, fun x => ?_⟩
  let r := ‖x‖
  let R := 1 + r
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg x)
  have hBR : 1 ≤ B * R ^ l := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hDer := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := Q) (n := j)
    Real.contDiff_exp hQ.1 (by exact_mod_cast le_top) x
    (C := Real.exp (Q x)) (D := B * R ^ l)
    (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_eq_abs, Real.abs_exp])
    (fun i hi hin => (hA i hin x).trans <|
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (le_self_pow₀ hBR (by omega)))
  have hg : (gaussianSchwartz b hb : E → ℂ) = Complex.ofRealLI ∘ (Real.exp ∘ Q) := by
    funext x
    rw [gaussianSchwartz_apply]
    rfl
  have hDer' : ‖iteratedFDeriv ℝ j (gaussianSchwartz b hb : E → ℂ) x‖ ≤
      j.factorial * Real.exp (Q x) * (B * R ^ l) ^ j := by
    rw [hg, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (Real.contDiff_exp.comp hQ.1).contDiffAt
      (by exact_mod_cast le_top)]
    exact hDer
  have hDec : R ^ p * Real.exp (-(b / 2 * r ^ 2)) ≤ D := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0))
      (k := p) (n := 0) le_rfl le_rfl G x
    simpa only [D, R, r, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.norm_map, G, gaussianSchwartz_apply, gaussian, Complex.norm_real,
      Real.norm_eq_abs, Real.abs_exp] using h
  have hComp : Real.exp (Q x) * Real.exp (u * r) ≤
      Real.exp (u ^ 2 / (2 * b)) * Real.exp (-(b / 2 * r ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hEq : u ^ 2 / (2 * b) + -(b / 2 * r ^ 2) - (Q x + u * r) =
        (b * r - u) ^ 2 / (2 * b) := by dsimp only [Q, r]; field_simp [hb.ne']; ring
    have hN : 0 ≤ (b * r - u) ^ 2 / (2 * b) := by positivity
    linarith
  calc
    _ ≤ R ^ k * (j.factorial * Real.exp (Q x) * (B * R ^ l) ^ j) * Real.exp (u * r) := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = (j.factorial : ℝ) * B ^ j * (Real.exp (Q x) * Real.exp (u * r)) * R ^ p := by
      rw [mul_pow, ← pow_mul, show p = k + l * j from rfl, pow_add]
      ring
    _ ≤ (j.factorial : ℝ) * B ^ j *
        (Real.exp (u ^ 2 / (2 * b)) * Real.exp (-(b / 2 * r ^ 2))) * R ^ p := by
      gcongr
    _ = (j.factorial : ℝ) * B ^ j * Real.exp (u ^ 2 / (2 * b)) *
        (R ^ p * Real.exp (-(b / 2 * r ^ 2))) := by ring
    _ ≤ _ := by gcongr

private def diagonalPolynomial {n : ℕ} (B : E [×n]→L[ℝ] ℂ) : Poly :=
  ∑ j : Fin n → Fin d, C (B (fun i => EuclideanSpace.basisFun (Fin d) ℝ (j i))) * ∏ i, X (j i)

private theorem eval_diagonalPolynomial {n : ℕ} (B : E [×n]→L[ℝ] ℂ) (x : E) :
    eval (fun i => (x i : ℂ)) (diagonalPolynomial B) = B (fun _ => x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hx : (∑ i, x i • b i) = x := b.sum_repr x
  have he := B.map_sum (fun (_ : Fin n) (i : Fin d) => x i • b i)
  simp only [hx, B.map_smul_univ] at he
  rw [he]
  simp only [diagonalPolynomial, map_sum, map_mul, eval_C, map_prod, eval_X, Complex.real_smul,
    Complex.ofReal_prod]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact mul_comm _ _

private theorem diagonal_derivative_bound {n : ℕ} (B : E [×n]→L[ℝ] ℂ) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => B (fun _ => x)) x‖ ≤ n.descFactorial i * ‖B‖ * ‖x‖ ^ (n - i) := by
  let Δ : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  have hΔ : ‖Δ‖ ≤ 1 := ContinuousLinearMap.norm_pi_le_of_le (fun _ => ContinuousLinearMap.norm_id_le) zero_le_one
  have hx : ‖Δ x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => le_rfl
  change ‖iteratedFDeriv ℝ i (B ∘ Δ) x‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ B.contDiff _ (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const]
  calc
    _ ≤ (n.descFactorial i * ‖B‖ * ‖Δ x‖ ^ (n - i)) * 1 := by
      gcongr
      · simpa only [Fintype.card_fin] using B.norm_iteratedFDeriv_le i (Δ x)
      · exact pow_le_one₀ (norm_nonneg _) hΔ
    _ ≤ _ := by rw [mul_one]; gcongr

private def taylorComponent (f : E → ℂ) (n : ℕ) : E [×n]→L[ℝ] ℂ :=
  ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n f 0

private theorem taylorPointwise (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (C A : ℝ)
    (hBound : ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * A ^ n) (x : E) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, taylorComponent f n (fun _ => x)) atTop (𝓝 (f x)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  apply tendsto_iff_norm_sub_tendsto_zero.2
  let K := A * ‖x‖
  have hlim : Tendsto (fun n : ℕ => C * K * (K ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul (C * K)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := (0 : E)) (y := x) (n := N)
    (fun t _ => (hf.of_le (by exact_mod_cast le_top : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffAt)
  let I : ℝ → ℂ := fun t => (1 - t) ^ N • iteratedFDeriv ℝ (N + 1) f (t • x) (fun _ => x)
  have hRem : f x - ∑ n ∈ Finset.range (N + 1), taylorComponent f n (fun _ => x) =
      (N.factorial : ℝ)⁻¹ • ∫ t in 0..1, I t := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa only [zero_add, taylorComponent, smul_apply, I] using hT
  rw [norm_sub_rev, hRem, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hI' (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖I t‖ ≤ C * K ^ (N + 1) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpow : ‖(1 - t) ^ N‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
    have hD := (iteratedFDeriv ℝ (N + 1) f (t • x)).le_opNorm (fun _ => x)
    simp only [Finset.prod_const, Finset.card_fin] at hD
    calc
      _ ≤ 1 * (‖iteratedFDeriv ℝ (N + 1) f (t • x)‖ * ‖x‖ ^ (N + 1)) := by
        change ‖(1 - t) ^ N • iteratedFDeriv ℝ (N + 1) f (t • x) (fun _ => x)‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul hpow hD (norm_nonneg _) zero_le_one
      _ ≤ (C * A ^ (N + 1)) * ‖x‖ ^ (N + 1) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hBound _ _) (by positivity)
      _ = C * K ^ (N + 1) := by dsimp only [K]; rw [mul_pow, mul_assoc]
  have hI : ‖∫ t in 0..1, I t‖ ≤ C * K ^ (N + 1) := by
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := I) (a := 0) (b := 1)
        (fun t ht => hI' t (Set.uIoc_subset_uIcc ht))
  calc
    _ ≤ (N.factorial : ℝ)⁻¹ * (C * K ^ (N + 1)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem taylorDerivativeBound (f : E → ℂ) (C A : ℝ)
    (hBound : ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * A ^ n)
    (n i : ℕ) (hi : i ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => taylorComponent f n (fun _ => y)) x‖ ≤
      C * A ^ i * ((A * ‖x‖) ^ (n - i) / (n - i).factorial) := by
  have hFac₁ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hFac₂ : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have hFrac : (n.descFactorial i : ℝ) * (n.factorial : ℝ)⁻¹ = ((n - i).factorial : ℝ)⁻¹ := by
    field_simp [hFac₁, hFac₂]
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial hi)
  have hB : ‖taylorComponent f n‖ ≤ (n.factorial : ℝ)⁻¹ * (C * A ^ n) := by
    rw [taylorComponent, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hBound n 0) (by positivity)
  calc
    _ ≤ n.descFactorial i * ‖taylorComponent f n‖ * ‖x‖ ^ (n - i) :=
      diagonal_derivative_bound _ i x
    _ ≤ n.descFactorial i * ((n.factorial : ℝ)⁻¹ * (C * A ^ n)) * ‖x‖ ^ (n - i) := by gcongr
    _ = ((n.descFactorial i : ℝ) * (n.factorial : ℝ)⁻¹) * (C * A ^ n * ‖x‖ ^ (n - i)) := by ring
    _ = _ := by
      rw [hFrac, show A ^ n = A ^ i * A ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hi],
        mul_pow, div_eq_mul_inv]
      ring

private theorem power_over_factorial_le (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    u ^ n / n.factorial ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * u) := by
  calc
    _ = ((1 / 2 : ℝ) * (2 * u)) ^ n / n.factorial := by ring_nf
    _ = (1 / 2 : ℝ) ^ n * ((2 * u) ^ n / n.factorial) := by rw [mul_pow, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp (x := 2 * u) (by positivity) n) (by positivity)

/-- If the derivatives of a smooth function are bounded by a geometric sequence uniformly in
space, its product with a positive-scale Gaussian is in the Schwartz closure of the polynomial
Gaussians of that scale. -/
def GaussianTaylorSchwartzStatement : Prop :=
  ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ f →
    ∀ (C A : ℝ), 0 ≤ C → 0 ≤ A →
    (∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * A ^ n) →
    ∃ Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Φ ∈ closure {Ψ | IsPolynomialGaussian b Ψ} ∧ ∀ x, Φ x = f x * gaussian b x

set_option maxHeartbeats 1000000 in
theorem gaussianTaylorSchwartz : GaussianTaylorSchwartzStatement := by
  intro dim b hb f hf C A hC hA hBound
  let V := EuclideanSpace ℝ (Fin dim)
  let G : 𝓢(V, ℂ) := gaussianSchwartz b hb
  let e : V ≃L[ℝ] (Fin dim → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim => ℝ)
  let ell (i : Fin dim) : V →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  let p (n : ℕ) := diagonalPolynomial (taylorComponent f n)
  let q (n : ℕ) (x : V) := taylorComponent f n (fun _ => x)
  have hp (n : ℕ) (x : V) : eval (fun i => (x i : ℂ)) (p n) = q n x := eval_diagonalPolynomial _ _
  have hq (n : ℕ) : (q n).HasTemperateGrowth := by
    have h := eval_hasTemperateGrowth ell (p n)
    change (fun x : V => eval (fun i => (x i : ℂ)) (p n)).HasTemperateGrowth at h
    simpa only [hp] using h
  let F (n : ℕ) : 𝓢(V, ℂ) := SchwartzMap.smulLeftCLM ℂ (q n) G
  have hF (n : ℕ) (x : V) : F n x = q n x * G x := by
    change SchwartzMap.smulLeftCLM ℂ (q n) G x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hq n), smul_eq_mul]
  have hSum (k j : ℕ) : Summable fun n => SchwartzMap.seminorm ℝ k j (F n) := by
    apply (summable_nat_add_iff j).mp
    choose M hM hweight using fun i : ℕ => weightedGaussianDerivativeBound (d := dim) b hb (2 * A) k (j - i)
    let K := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * A ^ i * M i)
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hC (pow_nonneg hA _)) (hM i))
    refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) ?_
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left K)
    intro l
    let n := l + j
    change SchwartzMap.seminorm ℝ k j (F n) ≤ K * (1 / 2 : ℝ) ^ l
    apply SchwartzMap.seminorm_le_bound ℝ k j _ (by positivity)
    intro x
    rw [show (F n : V → ℂ) = fun x => q n x * G x from funext (hF n)]
    refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_mul_le (hq n).1 (G.smooth ⊤) x (by exact_mod_cast le_top)) (by positivity)).trans ?_
    rw [Finset.mul_sum, show K = _ from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hin : i ≤ n := by dsimp [n]; omega
    have hpow : (1 / 2 : ℝ) ^ (n - i) ≤ (1 / 2 : ℝ) ^ l := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp [n]
      omega
    have hder : ‖iteratedFDeriv ℝ i (q n) x‖ ≤ C * A ^ i *
        ((1 / 2 : ℝ) ^ l * Real.exp (2 * A * ‖x‖)) := by
      refine (taylorDerivativeBound f C A hBound n i hin x).trans ?_
      have hg := power_over_factorial_le (A * ‖x‖) (by positivity) (n - i)
      rw [← mul_assoc] at hg
      exact mul_le_mul_of_nonneg_left
        (hg.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)) (by positivity)
    calc
      _ ≤ ‖x‖ ^ k * ((j.choose i : ℝ) * (C * A ^ i *
          ((1 / 2 : ℝ) ^ l * Real.exp (2 * A * ‖x‖))) * ‖iteratedFDeriv ℝ (j - i) G x‖) := by gcongr
      _ = (j.choose i : ℝ) * (C * A ^ i) *
          ((‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) G x‖) * Real.exp (2 * A * ‖x‖)) *
            (1 / 2 : ℝ) ^ l := by ring
      _ ≤ ((j.choose i : ℝ) * (C * A ^ i) * M i) * (1 / 2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hweight i x) (by positivity)) (by positivity)
      _ = _ := by ring
  obtain ⟨Φ, hΦ⟩ := tendsto_schwartz_sum V ℂ F hSum
  refine ⟨Φ, mem_closure_of_tendsto hΦ (Eventually.of_forall fun N => ?_), fun x => ?_⟩
  · refine ⟨∑ n ∈ Finset.range N, p n, fun x => ?_⟩
    simp only [sum_apply, map_sum, hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hF n x, show G x = gaussian b x from gaussianSchwartz_apply b hb x]
  · let ev : 𝓢(V, ℂ) →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
    have hE : Tendsto (fun N => (∑ n ∈ Finset.range N, F n) x) atTop (𝓝 (Φ x)) :=
      (ev.continuous.tendsto Φ).comp hΦ
    have hT := (taylorPointwise f hf C A hBound x).mul_const (G x)
    have hEq (N : ℕ) : (∑ n ∈ Finset.range N, F n) x = (∑ n ∈ Finset.range N, q n x) * G x := by
      simp only [sum_apply, hF, Finset.sum_mul]
    rw [← gaussianSchwartz_apply b hb]
    exact tendsto_nhds_unique hE (hT.congr fun N => (hEq N).symm)

end Langlands.Analysis.GaussianTaylorSchwartz
