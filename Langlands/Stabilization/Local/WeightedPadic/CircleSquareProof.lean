import Langlands.Stabilization.Local.WeightedPadic.CircleSquare
import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-! # Reflecting a polynomial at a unit root -/

noncomputable section
open Polynomial
open scoped ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic
namespace CircleFactor

private theorem extend {f g : Circle → ℂ} (x : Circle) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, z ≠ x → f z = g z) (z : Circle) : f z = g z := by
  let : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self _⟩
  have h : Set.EqOn f g {x}ᶜ := fun t ht => he t ht
  exact h.closure hf hg (dense_compl_singleton x z)

private theorem twice (x : Circle) (p : ℂ[X]) (k : Circle → ℂ)
    (hk : Continuous k) (hn : k x ≠ 0)
    (hp : ∀ z : Circle, ((z : ℂ) - x) * p.eval (z : ℂ) =
      (‖(z : ℂ) - x‖ : ℂ) * (k z * (‖p.eval (z : ℂ)‖ : ℂ))) : p.eval (x : ℂ) = 0 := by
  let r (z : Circle) := x ^ 2 / z
  let f (z : Circle) := p.eval (z : ℂ)
  let h (z : Circle) := k z * (‖f z‖ : ℂ)
  have cr : Continuous r := by unfold r; fun_prop
  have cf : Continuous f := p.continuous.comp continuous_subtype_val
  have ch : Continuous h := hk.mul (Complex.continuous_ofReal.comp cf.norm)
  have step (z : Circle) : ((z : ℂ) - x) * f z = (‖(z : ℂ) - x‖ : ℂ) * h z := hp z
  have he : -(x : ℂ) * (f x * h (r x)) = (x : ℂ) * (f (r x) * h x) := by
    refine extend (f := fun z => -(z : ℂ) * (f z * h (r z)))
      (g := fun z => (x : ℂ) * (f (r z) * h z)) x (by fun_prop) (by fun_prop) ?_ x
    intro z hz
    have e : (x : ℂ) * ((z : ℂ) - x) = -(z : ℂ) * ((r z : ℂ) - x) := by
      simp only [r, Circle.coe_div, Circle.coe_pow]
      field_simp
      ring
    have d : ‖(z : ℂ) - x‖ = ‖(r z : ℂ) - x‖ := by
      simpa only [norm_mul, norm_neg, Circle.norm_coe, one_mul] using congrArg norm e
    apply mul_left_cancel₀ (sub_ne_zero.mpr (mt Circle.ext hz))
    calc
      _ = -(z : ℂ) * (((z : ℂ) - x) * f z * h (r z)) := by ring
      _ = -(z : ℂ) * (((r z : ℂ) - x) * f (r z) * h z) := by rw [step,step,d]; ring
      _ = -(z : ℂ) * ((r z : ℂ) - x) * (f (r z) * h z) := by ring
      _ = _ := by rw [← e]; ring
  have rx : r x = x := by simp [r, pow_two]
  rw [rx, neg_mul] at he
  by_contra h0
  exact mul_ne_zero x.coe_ne_zero (mul_ne_zero h0 (mul_ne_zero hn
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)))) (neg_eq_self.mp he)

private theorem chord (x z : Circle) :
    ((z : ℂ) - x) ^ 2 = (-(z : ℂ) * x) * (‖(z : ℂ) - x‖ : ℂ) ^ 2 := by
  rw [← Complex.mul_conj', map_sub, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, Circle.coe_inv]
  field_simp
  ring

private theorem remove (x : Circle) (u : ℂ[X]) (k : Circle → ℂ) (hk : Continuous k)
    (hp : ∀ z : Circle, ((z : ℂ) - x) ^ 2 * u.eval (z : ℂ) =
      k z * (‖((z : ℂ) - x) ^ 2 * u.eval (z : ℂ)‖ : ℂ)) :
    ∀ z : Circle, u.eval (z : ℂ) = k z / (-(z : ℂ) * x) * (‖u.eval (z : ℂ)‖ : ℂ) := by
  have c : Continuous (fun z : Circle => k z / (-(z : ℂ) * x)) :=
    hk.div (by fun_prop) (by simp)
  have cu : Continuous (fun z : Circle => u.eval (z : ℂ)) := u.continuous.comp continuous_subtype_val
  refine extend x cu (c.mul (Complex.continuous_ofReal.comp cu.norm)) ?_
  intro z hz
  have h := hp z
  rw [norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow, chord] at h
  rw [div_mul_eq_mul_div, eq_div_iff (by simp : -(z : ℂ) * x ≠ 0)]
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mt Circle.ext hz)))))
  convert h using 1 <;> ring

end CircleFactor

open CircleFactor in
/-- Unit roots occur at least twice, and division by the square leaves
another polynomial with continuously extending phase. -/
theorem circleSquare : CircleSquareStatement := by
  intro q k hq hk hn he
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q k with
  | h n ih =>
    by_cases hr : ∀ x : Circle, q.eval (x : ℂ) ≠ 0
    · exact ⟨1, q, by simp, hr⟩
    push Not at hr
    obtain ⟨x,hx⟩ := hr
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show q.IsRoot (x : ℂ) from hx)
    have hz : p.eval (x : ℂ) = 0 := by
      refine twice x p k hk (hn x) (fun z => ?_)
      simpa only [hp,eval_mul,eval_sub,eval_X,eval_C,norm_mul,Complex.ofReal_mul,
        mul_assoc,mul_left_comm,mul_comm] using he z
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (x : ℂ) from hz)
    have eq : q = (X - C (x : ℂ)) ^ 2 * u := by rw [hp,hu,pow_two,mul_assoc]
    have hu0 : u ≠ 0 := right_ne_zero_of_mul (eq ▸ hq)
    have lt : u.natDegree < n := by
      rw [← hd,eq,natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero _)) hu0,
        natDegree_pow,natDegree_X_sub_C]
      omega
    have c : Continuous (fun z : Circle => k z / (-(z : ℂ) * x)) :=
      hk.div (by fun_prop) (by simp)
    obtain ⟨d,e,hde,he'⟩ := ih _ lt u _ hu0 c (fun z => div_ne_zero (hn z) (by simp))
      (remove x u k hk (fun z => by simpa only [eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C] using he z)) rfl
    exact ⟨(X - C (x : ℂ)) * d, e, by rw [eq,hde,mul_pow,mul_assoc], he'⟩

end Langlands.Stabilization.Local.WeightedPadic
