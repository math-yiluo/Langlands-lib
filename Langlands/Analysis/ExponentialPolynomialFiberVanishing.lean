import Langlands.Analysis.ExponentialPolynomialLeadingVanishing
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Leading fibers of a decaying exponential polynomial series -/

noncomputable section

set_option autoImplicit false

open Polynomial Filter Set Topology

namespace Langlands.Analysis

variable {ι : Type*}

/-- Interpolate the sum of polynomial values in one exponent fiber at equally spaced
nodes starting at `T`. The degree bound `d` determines the number of nodes. -/
def exponentialFiberPolynomial (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (T : ℝ) (b : ℂ) : ℂ[X] :=
  Lagrange.interpolate Finset.univ (fun j : Fin (d + 1) => ((T + j.val : ℝ) : ℂ))
    (fun j => ∑' i : z ⁻¹' {b}, (p i).eval ((T + j.val : ℝ) : ℂ))

private theorem hasSum_exponentialFiberPolynomial (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ)
    (hp : ∀ i, (p i).natDegree ≤ d) (T : ℝ)
    (hs : ∀ t : ℝ, T ≤ t → Summable fun i => (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ)))
    (b : ℂ) :
    (exponentialFiberPolynomial p z d T b).natDegree ≤ d ∧
    ∀ x : ℂ, HasSum (fun i : z ⁻¹' {b} => (p i).eval x)
      ((exponentialFiberPolynomial p z d T b).eval x) := by
  let a (j : Fin (d + 1)) := ((T + j.val : ℝ) : ℂ)
  have ha : Function.Injective a := fun i j h => by simpa [a, Fin.ext_iff] using h
  have hsum (j : Fin (d + 1)) : Summable fun i : z ⁻¹' {b} => (p i).eval (a j) := by
    have h := ((hs (T + j.val) (by simp)).subtype (z ⁻¹' {b})).mul_right
      (Complex.exp (b * a j))⁻¹
    refine h.congr fun i => ?_
    change (p i.val).eval (a j) * Complex.exp (z i.val * a j) * _ = _
    rw [show z i.val = b from i.property, mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
  constructor
  · apply natDegree_le_iff_degree_le.mpr
    unfold exponentialFiberPolynomial
    exact (Lagrange.degree_interpolate_le (s := Finset.univ) _ ha.injOn).trans (by simp)
  · intro x
    let L (j : Fin (d + 1)) := (Lagrange.basis Finset.univ a j).eval x
    have hi (i : ι) : (p i).eval x = ∑ j, (p i).eval (a j) * L j := by
      have hd : (p i).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
        simpa using (natDegree_le_iff_degree_le.mp (hp i)).trans_lt
          (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) by exact_mod_cast d.lt_succ_self)
      simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, L] using
        congrArg (fun q : ℂ[X] => q.eval x) (Lagrange.eq_interpolate ha.injOn hd)
    simp only [hi, exponentialFiberPolynomial, Lagrange.interpolate_apply, eval_finsetSum,
      eval_mul, eval_C]
    exact hasSum_sum (fun j _ => (hsum j).hasSum.mul_right (L j))

/-- If a decaying series has only finitely many distinct neutral exponents and a
uniform gap to the remaining terms, every neutral fiber sums to the zero polynomial. -/
theorem hasSum_zero_of_neutral_exponentialFiber (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (f : ℝ → ℂ)
    {B : Set ℂ} (hB : B.Finite) (hre : ∀ b ∈ B, b.re = 0)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ i, p i ≠ 0 → z i ∉ B → (z i).re ≤ -δ)
    (hp : ∀ i, (p i).natDegree ≤ d)
    (hs : ∀ᶠ t : ℝ in atTop,
      HasSum (fun i => (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) (f t))
    (hf : Tendsto f atTop (𝓝 0)) {b : ℂ} (hb : b ∈ B) (x : ℂ) :
    HasSum (fun i : z ⁻¹' {b} => (p i).eval x) 0 := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp hs
  let q := exponentialFiberPolynomial p z d T
  have hq := hasSum_exponentialFiberPolynomial p z d hp T (fun t h => (ht t h).summable)
  have hqgap (c : ℂ) (hc : q c ≠ 0) (hn : c ∉ B) : c.re ≤ -δ := by
    by_contra he
    have hz (i : z ⁻¹' {c}) : p i = 0 := by
      by_contra h
      have hzi : z i = c := i.property
      exact he (hzi ▸ hgap i h (by rwa [hzi]))
    apply hc
    simp [q, exponentialFiberPolynomial, hz]
  have hsum (t : ℝ) (ht' : T ≤ t) :
      HasSum (fun c => (q c).eval (t : ℂ) * Complex.exp (c * (t : ℂ))) (f t) := by
    refine (ht t ht').tsum_fiberwise z |>.congr_fun fun c => ?_
    have he (i : z ⁻¹' {c}) : z i = c := i.property
    simp only [he]
    exact (((hq c).2 (t : ℂ)).mul_right (Complex.exp (c * (t : ℂ)))).tsum_eq.symm
  have hzero := exponentialPolynomialLeadingVanishing q id d f hB (injOn_id _) hre hδ hqgap
    (fun c => (hq c).1) (eventually_atTop.mpr ⟨T, fun t ht' =>
      ⟨(hsum t ht').summable.norm, hsum t ht'⟩⟩) hf b hb
  have h := (hq b).2 x
  change HasSum _ ((q b).eval x) at h
  simpa only [hzero, eval_zero] using h

end Langlands.Analysis
