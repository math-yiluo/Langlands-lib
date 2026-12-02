import Langlands.Analysis.PolynomialExponentialLimitLoose
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! # Sampling the zero-exponent part of a polynomial exponential

For fixed exponents and a degree bound, evaluation of the zero-exponent polynomial at
a base point is a fixed linear combination of evaluations of the sum in any open
neighborhood of that point. Consequently a derivative in a separate parameter passes
to the zero-exponent polynomial if the derivative has the same exponent and degree bounds.
-/

noncomputable section

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

private theorem exists_zeroExponentSamples_real (S : Finset ℂ) (h0 : 0 ∈ S) (d : ℕ)
    {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (s : Finset U) (w : s → ℂ),
      ∀ p : S → degreeLT ℂ (d + 1),
        (p ⟨0, h0⟩ : ℂ[X]).eval 0 =
          ∑ t : s, w t * ev Finset.univ Subtype.val
            (fun c : S => (p c : ℂ[X])) t.val.val := by
  classical
  let P := S → degreeLT ℂ (d + 1)
  let E (t : U) : P →ₗ[ℂ] ℂ :=
    ∑ c : S, Complex.exp (c.val * (t.val : ℂ)) •
      ((leval (t.val : ℂ)).comp ((degreeLT ℂ (d + 1)).subtype.comp (LinearMap.proj c)))
  have hE (t : U) (p : P) :
      E t p = ev Finset.univ Subtype.val (fun c : S => (p c : ℂ[X])) t.val := by
    simp only [E, ev, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, leval_apply,
      Submodule.subtype_apply, smul_eq_mul, mul_comm]
    rfl
  have hvanish (p : P) (hp : ∀ t, E t p = 0) : p = 0 := by
    let e := (Fintype.equivFin S).symm
    let c : Fin (Fintype.card S) → ℂ := fun j => (e j).val
    let q : Fin (Fintype.card S) → ℂ[X] := fun j => (p (e j) : ℂ[X])
    have hdeg (j : Fin (Fintype.card S)) : (q j).natDegree ≤ d :=
      natDegree_le_iff_degree_le.mpr <| mem_degreeLE.mp <| by
        rw [← degreeLT_succ_eq_degreeLE]
        exact (p (e j)).property
    obtain ⟨Y, hY⟩ := ev_eq_sol_shape (fun _ => d) c q hdeg
    have hline (t : ℝ) :
        ev Finset.univ c q t = ev Finset.univ Subtype.val (fun j : S => (p j : ℂ[X])) t :=
      e.sum_comp (fun j => (p j : ℂ[X]).eval (t : ℂ) * Complex.exp (j.val * (t : ℂ)))
    have hY0 : Y = 0 := eq_zero_of_sol_eq_zero hU hne (fun t ht => by
      rw [← hY t, hline, ← hE ⟨t, ht⟩]
      exact hp ⟨t, ht⟩)
    have hall (t : ℝ) :
        ev Finset.univ Subtype.val (fun j : S => (p j : ℂ[X])) t = 0 := by
      rw [← hline, hY, hY0]
      simp [sol]
    funext j
    apply Subtype.ext
    exact ev_eq_zero_of_forall Finset.univ Subtype.val
      (fun _ _ _ _ h => Subtype.ext h) _ hall j (Finset.mem_univ _)
  obtain ⟨s, hs⟩ := exists_finset_separating E hvanish
  let sample : P →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun t : s => E t.val
  have hker : LinearMap.ker sample = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun p hp => hs p fun t ht => congrFun hp ⟨t, ht⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective sample hker
  let read : P →ₗ[ℂ] ℂ :=
    (leval 0).comp ((degreeLT ℂ (d + 1)).subtype.comp (LinearMap.proj ⟨0, h0⟩))
  let coeff := read.comp L
  refine ⟨s, fun t => coeff (fun t' => if t = t' then 1 else 0), fun p => ?_⟩
  have hr : coeff (sample p) = (p ⟨0, h0⟩ : ℂ[X]).eval 0 := by
    change read ((L.comp sample) p) = _
    rw [hL]
    rfl
  rw [← hr, LinearMap.pi_apply_eq_sum_univ coeff]
  exact Finset.sum_congr rfl fun t _ => by
    rw [smul_eq_mul, mul_comm]
    congr 1
    exact hE t.val p

open Langlands.Global (polynomialFunctions)

/-- In an open neighborhood of `x`, finitely many fixed samples of a polynomial-exponential
sum determine the value at `x` of the polynomial multiplying the zero exponent. -/
def PolynomialExponentialCoefficientSamplingStatement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (h0 : 0 ∈ S) (d : ℕ) {U : Set V} {x : V},
    IsOpen U → x ∈ U →
    ∃ (m : ℕ) (point : Fin m → U) (weight : Fin m → ℂ),
      ∀ p : S → V → ℂ, (∀ a, p a ∈ polynomialFunctions V d) →
        p ⟨0, h0⟩ x = ∑ j, weight j *
          ∑ a : S, p a (point j) * Complex.exp (a.val (point j))

/-- Restrict to a generic line through the base point and sample the resulting one-variable
polynomial exponential. -/
theorem polynomialExponentialCoefficientSampling : PolynomialExponentialCoefficientSamplingStatement := by
  classical
  intro V _ _ S h0 d U x hU hx
  obtain ⟨v, hv⟩ := exists_separating S
  let line (t : ℝ) := x + t • v
  let I := line ⁻¹' U
  have hI : IsOpen I := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hzero : (0 : ℝ) ∈ I := by simpa [I, line] using hx
  let e : S ↪ ℂ := ⟨fun a => a.val v, fun a b hab => Subtype.ext (hv a a.property b b.property hab)⟩
  let A := Finset.univ.map e
  have hA0 : 0 ∈ A :=
    Finset.mem_map.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩
  let label : S ≃ A :=
    Equiv.ofBijective
      (fun a : S => ⟨e a, Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => e.injective (congrArg Subtype.val h), fun ⟨_, ha⟩ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
        exact ⟨a, rfl⟩⟩
  obtain ⟨s, w, hw⟩ := exists_zeroExponentSamples_real A hA0 d hI ⟨0, hzero⟩
  let index := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun j => ⟨line (index j).val.val, (index j).val.property⟩,
    fun j => w (index j), fun p hp => ?_⟩
  choose q hq hqeval using fun a => exists_line_poly (hp a) x v
  let r (a : S) : degreeLT ℂ (d + 1) :=
    ⟨Complex.exp (a.val x) • q a, by
      apply Submodule.smul_mem
      rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
      exact natDegree_le_iff_degree_le.mp (hq a)⟩
  have hlabel (a : S) : (label a).val = a.val v := rfl
  have hlabel0 : label ⟨0, h0⟩ = ⟨0, hA0⟩ := Subtype.ext (hlabel ⟨0, h0⟩)
  have hf (t : ℝ) :
      ev Finset.univ Subtype.val (fun a : A => (r (label.symm a) : ℂ[X])) t =
        ∑ a : S, p a (line t) * Complex.exp (a.val (line t)) := by
    rw [ev, ← label.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    rw [label.symm_apply_apply, hlabel]
    change (Complex.exp (a.val x) • q a).eval (t : ℂ) * Complex.exp (a.val v * (t : ℂ)) =
      p a (x + t • v) * Complex.exp (a.val (x + t • v))
    rw [eval_smul, smul_eq_mul, hqeval, map_add, map_smul, Complex.real_smul, Complex.exp_add,
      mul_comm (t : ℂ) (a.val v)]
    ring
  have hz : (r (label.symm ⟨0, hA0⟩) : ℂ[X]).eval 0 = p ⟨0, h0⟩ x := by
    rw [← hlabel0, label.symm_apply_apply]
    simpa [r] using (hqeval ⟨0, h0⟩ 0).symm
  calc
    p ⟨0, h0⟩ x = _ := hz.symm
    _ = ∑ t : s, w t * ev Finset.univ Subtype.val
          (fun a : A => (r (label.symm a) : ℂ[X])) t.val.val :=
      hw (fun a => r (label.symm a))
    _ = _ := by
      simp only [hf]
      exact (index.sum_comp (fun t => w t * ∑ a : S,
        p a (line t.val.val) * Complex.exp (a.val (line t.val.val)))).symm

/-- On an open neighborhood in the polynomial-exponential variable, differentiation in a
real parameter passes to the value of the zero-exponent polynomial at the base point.
The family near the differentiation point and the pointwise derivative have the same finite
exponent set and degree bound. -/
theorem hasDerivAt_zeroExponentPolynomial
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (h0 : 0 ∈ S) (d : ℕ) {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) {u₀ : ℝ} (p : ℝ → S → V → ℂ) (q : S → V → ℂ)
    (hp : ∀ᶠ u in 𝓝 u₀, ∀ a, p u a ∈ polynomialFunctions V d)
    (hq : ∀ a, q a ∈ polynomialFunctions V d)
    (hderiv : ∀ y ∈ U, HasDerivAt
      (fun u => ∑ a : S, p u a y * Complex.exp (a.val y))
      (∑ a : S, q a y * Complex.exp (a.val y)) u₀) :
    HasDerivAt (fun u => p u ⟨0, h0⟩ x) (q ⟨0, h0⟩ x) u₀ := by
  classical
  obtain ⟨m, point, weight, hsample⟩ := polynomialExponentialCoefficientSampling V S h0 d hU hx
  have hsum : HasDerivAt
      (fun u => ∑ j, weight j * ∑ a : S, p u a (point j) * Complex.exp (a.val (point j)))
      (∑ j, weight j * ∑ a : S, q a (point j) * Complex.exp (a.val (point j))) u₀ :=
    HasDerivAt.fun_sum fun j _ => by
      simpa only [Pi.smul_def, smul_eq_mul] using
        (hderiv (point j) (point j).property).const_smul (weight j)
  rw [hsample q hq]
  exact hsum.congr_of_eventuallyEq (hp.mono fun u hu => hsample (p u) hu)

end Langlands.Analysis.PolyExpLimit
