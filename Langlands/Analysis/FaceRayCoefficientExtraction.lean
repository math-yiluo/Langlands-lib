import Langlands.Analysis.PolynomialExponentialLimitOneDim
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.Polynomial

/-! # Extracting a highest-degree coefficient on a ray -/

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis

private theorem exists_phase_samples {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ)
    (hz : Function.Injective z) (j : ι) :
    ∃ (S : Finset ℝ) (w : S → ℂ), ∀ i : ι,
      (∑ u : S, w u * Complex.exp (z i * (u.val : ℂ))) = if i = j then 1 else 0 := by
  classical
  let ev (u : ℝ) : (ι → ℂ) →ₗ[ℂ] ℂ :=
    ∑ i, Complex.exp (z i * (u : ℂ)) • LinearMap.proj i
  have hev (u : ℝ) (v : ι → ℂ) :
      ev u v = ∑ i, v i * Complex.exp (z i * (u : ℂ)) := by
    simp only [ev, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, mul_comm]
  obtain ⟨S, hS⟩ := PolyExpLimit.exists_finset_separating ev (fun v hv => by
    funext i
    have h := PolyExpLimit.ev_eq_zero_of_forall Finset.univ z hz.injOn
      (fun i => C (v i))
      (fun u => by simpa [PolyExpLimit.ev, ← hev] using hv u) i (Finset.mem_univ _)
    simpa using congrArg (eval 0) h)
  let sample : (ι → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun u : S => ev u
  have hker : LinearMap.ker sample = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hS v fun u hu => congrFun hv (⟨u, hu⟩ : S)
  obtain ⟨L, hL⟩ := sample.exists_leftInverse_of_injective hker
  let read : (S → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj j).comp L
  let w (u : S) := read (fun v => if u = v then 1 else 0)
  have hread (v : ι → ℂ) : ∑ u : S, w u * ev u v = v j := by
    have h : read (sample v) = v j := by
      change ((L.comp sample) v) j = _
      rw [hL]
      rfl
    rw [LinearMap.pi_apply_eq_sum_univ read] at h
    simpa [sample, w, smul_eq_mul, mul_comm] using h
  refine ⟨S, w, fun i => ?_⟩
  simpa [hev, Pi.single_apply, Finset.sum_ite_eq, eq_comm] using hread (Pi.single i (1 : ℂ))

private theorem tendsto_inv_ofReal_add (u : ℝ) :
    Tendsto (fun t : ℝ => ((↑(t + u) : ℂ)⁻¹)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop u tendsto_id)
  have h' := (Complex.continuous_ofReal.tendsto 0).comp h
  rw [Complex.ofReal_zero] at h'
  exact h'.congr fun t => Complex.ofReal_inv (t + u)

private theorem tendsto_eval_div_pow_add (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d) (u : ℝ) :
    Tendsto (fun t : ℝ => p.eval (↑(t + u) : ℂ) / (↑(t + u) : ℂ) ^ d)
      atTop (𝓝 (p.coeff d)) := by
  have hzero : (reflect d p).eval 0 = p.coeff d := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  rw [← hzero]
  refine (((reflect d p).continuous.tendsto 0).comp (tendsto_inv_ofReal_add u)).congr' ?_
  filter_upwards [eventually_gt_atTop (-u)] with t ht
  have h : (↑(t + u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let _ := invertibleOfNonzero h
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) (↑(t + u) : ℂ) d p hp
  rw [eval₂_id, eval₂_id, invOf_eq_inv] at he
  exact (eq_div_iff (pow_ne_zero d h)).mpr he

private theorem tendsto_phase_mul_zero {g : ℝ → ℂ} (hg : Tendsto g atTop (𝓝 0))
    {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) * g t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re, hz] using
    tendsto_zero_iff_norm_tendsto_zero.mp hg

/-- Fixed finite shifts recover the degree-`d` coefficient of a chosen imaginary exponent
from an expansion on a ray with a vanishing remainder. The shifts and weights depend on the
finite exponent family and the chosen exponent. -/
def FaceRayCoefficientExtractionStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (z : ι → ℂ), Function.Injective z → (∀ i, (z i).re = 0) →
    ∀ j : ι, ∃ (S : Finset ℝ) (w : S → ℂ), ∀ (d : ℕ) (p : ι → ℂ[X]) (f r : ℝ → ℂ),
      (∀ i, (p i).natDegree ≤ d) → Tendsto r atTop (𝓝 0) →
      (∀ᶠ t : ℝ in atTop,
        f t = (∑ i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) + r t) →
      Tendsto (fun t : ℝ => Complex.exp (-z j * (t : ℂ)) *
        ∑ u : S, w u * (f (t + u.val) / (↑(t + u.val) : ℂ) ^ d))
        atTop (𝓝 ((p j).coeff d))

set_option maxHeartbeats 600000 in
theorem faceRayCoefficientExtraction : FaceRayCoefficientExtractionStatement := by
  classical
  intro ι _ z hinj hz j
  obtain ⟨S, w, hw⟩ := exists_phase_samples z hinj j
  refine ⟨S, w, fun d p f r hp hr hf => ?_⟩
  let A (i : ι) (t : ℝ) :=
    ∑ u : S, w u * Complex.exp (z i * (u.val : ℂ)) *
      ((p i).eval (↑(t + u.val) : ℂ) / (↑(t + u.val) : ℂ) ^ d)
  let R (t : ℝ) := ∑ u : S, w u * (r (t + u.val) / (↑(t + u.val) : ℂ) ^ d)
  have hA (i : ι) :
      Tendsto (A i) atTop (𝓝 (if i = j then (p j).coeff d else 0)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset S) fun u _ =>
      (tendsto_eval_div_pow_add (p i) (hp i) u.val).const_mul
        (w u * Complex.exp (z i * (u.val : ℂ)))
    rw [← Finset.sum_mul, hw i] at h
    by_cases hij : i = j
    · simpa [A, hij] using h
    · simpa [A, hij] using h
  have hR : Tendsto R atTop (𝓝 0) := by
    have h (u : S) : Tendsto (fun t : ℝ =>
        w u * (r (t + u.val) / (↑(t + u.val) : ℂ) ^ d)) atTop (𝓝 0) := by
      have hru := hr.comp (tendsto_atTop_add_const_right atTop u.val tendsto_id)
      simpa only [Function.comp_apply, id_eq, inv_pow, div_eq_mul_inv, zero_mul, mul_zero] using
        (hru.mul ((tendsto_inv_ofReal_add u.val).pow d)).const_mul (w u)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset S) fun u _ => h u
  have hterm (i : ι) : Tendsto (fun t : ℝ => Complex.exp ((z i - z j) * (t : ℂ)) * A i t)
      atTop (𝓝 (if i = j then (p j).coeff d else 0)) := by
    by_cases hij : i = j
    · simpa [hij] using hA j
    · rw [ite_eq_right hij]
      exact tendsto_phase_mul_zero (by simpa [hij] using hA i) (by simp [hz])
  have hsum : Tendsto (fun t : ℝ =>
      (∑ i, Complex.exp ((z i - z j) * (t : ℂ)) * A i t) +
        Complex.exp (-z j * (t : ℂ)) * R t) atTop (𝓝 ((p j).coeff d)) := by
    have hneg : (-z j).re = 0 := by simp [hz]
    simpa only [Fintype.sum_ite_eq', add_zero] using
      (tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => hterm i).add
        (tendsto_phase_mul_zero hR hneg)
  refine hsum.congr' ?_
  have hshift : ∀ᶠ t : ℝ in atTop, ∀ u : S,
      f (t + u.val) =
        (∑ i, (p i).eval (↑(t + u.val) : ℂ) * Complex.exp (z i * (↑(t + u.val) : ℂ))) +
          r (t + u.val) := by
    rw [Filter.eventually_all]
    intro u
    exact (tendsto_atTop_add_const_right atTop u.val tendsto_id).eventually hf
  filter_upwards [hshift] with t ht
  have he (i : ι) (u : S) :
      Complex.exp (z i * (↑(t + u.val) : ℂ)) =
        Complex.exp (z i * (t : ℂ)) * Complex.exp (z i * (u.val : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have heval (u : S) :
      f (t + u.val) / (↑(t + u.val) : ℂ) ^ d =
        (∑ i, Complex.exp (z i * (t : ℂ)) * Complex.exp (z i * (u.val : ℂ)) *
          ((p i).eval (↑(t + u.val) : ℂ) / (↑(t + u.val) : ℂ) ^ d)) +
          r (t + u.val) / (↑(t + u.val) : ℂ) ^ d := by
    rw [ht u, add_div, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
  have hweighted :
      (∑ u : S, w u * (f (t + u.val) / (↑(t + u.val) : ℂ) ^ d)) =
        (∑ i, Complex.exp (z i * (t : ℂ)) * A i t) + R t := by
    dsimp only [A, R]
    simp_rw [heval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
  rw [hweighted, mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

end Langlands.Analysis
