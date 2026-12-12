import Langlands.Analysis.PolynomialExponentialLimitOneDim

/-! # Exact recovery of polynomial-exponential coefficients from samples -/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace Langlands.Analysis

/-- For finitely many distinct exponents and a degree bound, there is a fixed
finite sample set and a linear recovery map for all polynomial coefficients. -/
def FiniteExponentialPolynomialSamplesStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (z : ι → ℂ) (d : ℕ), Function.Injective z →
    ∃ (S : Finset ℝ) (read : (S → ℂ) →ₗ[ℂ] (ι → Fin (d + 1) → ℂ)),
      ∀ p : ι → ℂ[X], (∀ i, (p i).natDegree ≤ d) →
        ∀ i j, read (fun u : S => ∑ a, (p a).eval (u.val : ℂ) *
          Complex.exp (z a * (u.val : ℂ))) i j = (p i).coeff j.val

set_option maxHeartbeats 600000 in
theorem finiteExponentialPolynomialSamples : FiniteExponentialPolynomialSamplesStatement := by
  classical
  intro ι _ z d hz
  let V := ι → Fin (d + 1) → ℂ
  let pol (v : V) (i : ι) : ℂ[X] := ∑ j : Fin (d + 1), monomial j.val (v i j)
  let ev (u : ℝ) : V →ₗ[ℂ] ℂ :=
    ∑ i : ι, ∑ j : Fin (d + 1), (((u : ℂ) ^ j.val * Complex.exp (z i * (u : ℂ))) •
      ((LinearMap.proj j : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.proj i)))
  have hev (u : ℝ) (v : V) :
      ev u v = ∑ i, (pol v i).eval (u : ℂ) * Complex.exp (z i * (u : ℂ)) := by
    simp only [ev, pol, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, eval_finsetSum, eval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (↑u ^ j.val * Complex.exp (z i * (u : ℂ))) * v i j = _
    ring
  have hcoeff (v : V) (i : ι) (j : Fin (d + 1)) : (pol v i).coeff j.val = v i j := by
    simp only [pol, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      exact ite_eq_right (fun h => hne (Fin.ext h))
    · simp
  obtain ⟨S, hS⟩ := PolyExpLimit.exists_finset_separating ev (fun v hv => by
    funext i j
    have h := PolyExpLimit.ev_eq_zero_of_forall Finset.univ z hz.injOn (pol v)
      (fun u => by simpa only [PolyExpLimit.ev, ← hev] using hv u) i (Finset.mem_univ _)
    change v i j = 0
    rw [← hcoeff v i j, h, coeff_zero])
  let sample : V →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun u : S => ev u
  have hker : LinearMap.ker sample = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hS v fun u hu => congrFun hv (⟨u, hu⟩ : S)
  obtain ⟨read, hread⟩ := sample.exists_leftInverse_of_injective hker
  refine ⟨S, read, fun p hp i j => ?_⟩
  let v : V := fun i j => (p i).coeff j.val
  have hpol (i : ι) (u : ℝ) : (pol v i).eval (u : ℂ) = (p i).eval (u : ℂ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hp i))]
    simp only [pol, eval_finsetSum, eval_monomial, v]
    exact Fin.sum_univ_eq_sum_range (fun j => (p i).coeff j * (u : ℂ) ^ j) (d + 1)
  have hsample : sample v = fun u : S =>
      ∑ a, (p a).eval (u.val : ℂ) * Complex.exp (z a * (u.val : ℂ)) := by
    funext u
    change ev u v = _
    simp only [hev, hpol]
  rw [← hsample]
  change ((read.comp sample) v) i j = v i j
  rw [hread]
  rfl

end Langlands.Analysis
