import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Mathlib.Topology.Algebra.Polynomial

/-! # Regular functions for the two half-shifts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MiddleUnit
open NormalizedIntertwining Polynomial
universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

abbrev S := Fin 2 → ℂ

abbrev point := RankinSelberg.spectralPoint T.residueCardinality
abbrev half := point T (1 / 2)
abbrev diff (s : S) := s 0 - s 1
abbrev x (s : S) := point T (diff s)
abbrev eps (e : ℂˣ × ℤ) := RankinSelberg.epsilonMonomial T.residueCardinality e.1 e.2

private theorem point_ne (z : ℂ) : point T z ≠ 0 :=
  RankinSelberg.spectralPoint_ne_zero_of_pos (lt_trans Nat.zero_lt_one T.residueCardinality_gt_one) z

private theorem x_zero : x T 0 = 1 := by simp [x, diff, point, RankinSelberg.spectralPoint]

private theorem point_neg (z : ℂ) : point T (-z) = (point T z)⁻¹ := by
  unfold point RankinSelberg.spectralPoint
  rw [Complex.cpow_neg]

private theorem plus (z w : ℂ) : point T (z + w) = point T z * point T w :=
  spectralPoint_add (T := T) z w

/-- A regular representative nonvanishing at the origin of the two coarse variables. -/
private def Good (f : S → ℂ) : Prop :=
  ∃ a : RegularFunction T (Fin 2), regularEval T a 0 ≠ 0 ∧ ∀ s, regularEval T a s = f s

variable {T} in
private theorem Good.mul {f g : S → ℂ} (hf : Good T f) (hg : Good T g) :
    Good T (fun s => f s * g s) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨a*b, mul_ne_zero ha hb, fun s => by rw [regularEval_mul, ea, eb]⟩

private theorem shifted_eps (e : ℂˣ × ℤ) (v : ℂ) :
    Good T (fun s => eps T e (v + diff s)) := by
  let c := (e.1 : ℂ) * point T v ^ e.2
  let a := algebraMap ℂ (RegularFunction T (Fin 2)) c *
    evalRegular T (pairUniformizer T (0 : Fin 2) 1 ^ e.2)
  have ha (s : S) : regularEval T a s = eps T e (v + diff s) := by
    unfold a
    rw [regularEval_mul, regularEval_algebraMap,
      regularEval_evalRegular_zpow, regularEval_pairUniformizer]
    change c * x T s ^ e.2 = (e.1 : ℂ) * point T (v + diff s) ^ e.2
    rw [plus, mul_zpow, ← mul_assoc]
  refine ⟨a, ?_, ha⟩
  rw [ha]
  exact RankinSelberg.epsilonMonomial_ne_zero _ T.residueCardinality_real_pos _ _ _

private theorem at_x (H : ℂ[X]) (h : H.eval 1 ≠ 0) : Good T (fun s => H.eval (x T s)) := by
  let a := aeval (evalRegular T (pairUniformizer T (0 : Fin 2) 1)) H
  have ha (s : S) : regularEval T a s = H.eval (x T s) := by
    unfold a
    rw [regularEval_aeval, regularEval_pairUniformizer]
  exact ⟨a, by rw [ha, x_zero]; exact h, ha⟩

private theorem at_inv (H : ℂ[X]) (h : H.eval 1 ≠ 0) : Good T (fun s => H.eval (x T s)⁻¹) := by
  let a := aeval (evalRegular T (pairUniformizer T (1 : Fin 2) 0)) H
  have ha (s : S) : regularEval T a s = H.eval (x T s)⁻¹ := by
    unfold a
    rw [regularEval_aeval, regularEval_pairUniformizer]
    change H.eval (point T (s 1 - s 0)) = H.eval (point T (s 0 - s 1))⁻¹
    rw [← point_neg, neg_sub]
  exact ⟨a, by rw [ha, x_zero, inv_one]; exact h, ha⟩

/-- Extract the common order of vanishing at one before taking the reversal. -/
private theorem remove_root (P Q : ℂ[X]) (hq : Q ≠ 0)
    (hshift : ∀ z, Q.eval z = P.eval (half T * z))
    (hrec : ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      P.eval z = k * (-z)^d * P.eval z⁻¹) :
    ∃ (f g : S → ℂ), Good T f ∧ Good T g ∧ ∀ s,
      f s * P.eval ((half T)⁻¹ * x T s) = g s * Q.eval (x T s) := by
  obtain ⟨d,k,hk,hr⟩ := hrec
  let m := Q.rootMultiplicity 1
  let H := Q /ₘ (X - C 1) ^ m
  have hH : H.eval 1 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hq
  have hq' (z : ℂ) : Q.eval z = (z - 1)^m * H.eval z := by
    have h := congrArg (Polynomial.eval z) (pow_mul_divByMonic_rootMultiplicity_eq Q 1)
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using h.symm
  let A : ℂ[X] := C k * (-(C (half T)⁻¹ * X))^d
  let B : ℂ[X] := (-X)^m * H
  have hu : half T ≠ 0 := point_ne T _
  have hA : A.eval 1 ≠ 0 := by simp [A, hk, hu]
  have hB : B.eval 1 ≠ 0 := by simp [B, hH]
  refine ⟨_, _, at_x T H hH, (at_x T A hA).mul (at_inv T B hB), fun s => ?_⟩
  have hx : x T s ≠ 0 := point_ne T _
  have einv : ((half T)⁻¹ * x T s)⁻¹ = half T * (x T s)⁻¹ := by
    rw [mul_inv, inv_inv]
  have sub : (x T s)⁻¹ - 1 = -(x T s)⁻¹ * (x T s - 1) := by
    rw [neg_mul, mul_sub, inv_mul_cancel₀ hx, mul_one, neg_sub]
  rw [hr _ (mul_ne_zero (inv_ne_zero hu) hx), einv, ← hshift, hq', hq', sub, mul_pow]
  simp only [A, B, eval_mul, eval_pow, eval_neg, eval_C, eval_X]
  ring

private theorem chamber (P : ℂ[X]) (hP : P.eval 0 = 1) (u v : ℂ) :
    ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
      P.eval (u * x T s) * P.eval (v * x T s) ≠ 0 := by
  let A := P.comp (C u * X) * P.comp (C v * X)
  have hA (z : ℂ) : A.eval z = P.eval (u*z) * P.eval (v*z) := by
    simp [A, eval_comp]
  have hc : Continuous (x T) :=
    ((continuous_apply (0 : Fin 2)).sub (continuous_apply 1)).neg.const_cpow
      (.inl (residueCardinality_complex_ne_zero (T := T)))
  refine ⟨{s | A.eval (x T s) ≠ 0}, isOpen_ne_fun (A.continuous.comp hc) continuous_const,
    ?_, fun s hs => by rw [← hA]; exact hs⟩
  by_contra h
  have hzero : A = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (RankinSelberg.infinite_spectralPoints_on_right T.residueCardinality_gt_one 0).mono
    rintro _ ⟨r,_,rfl⟩
    have he : A.eval (x T ![(r : ℂ),0]) = 0 := by
      by_contra hne
      exact h ⟨_,hne⟩
    simpa [x, diff, point] using he
  have h1 : A.eval 0 = 1 := by simp [hA, hP]
  simp [hzero] at h1

/-- The four scalar functions can use arbitrary epsilon monomials. The identity
is cleared everywhere, and a nonempty open set avoids the refined numerator zeros. -/
theorem compare (P Q : ℂ[X]) (hP : P.eval 0 = 1) (hQ : Q ≠ 0)
    (hshift : ∀ z, Q.eval z = P.eval (half T * z))
    (hrec : ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      P.eval z = k * (-z)^d * P.eval z⁻¹)
    (e e₀ e₁ : ℂˣ × ℤ) (N D N' D' : S → ℂ)
    (hN : ∀ s, N s = Q.eval (point T (1 + diff s)))
    (hD : ∀ s, D s = Q.eval (x T s) * eps T e (diff s))
    (hN' : ∀ s, N' s = P.eval (point T (1/2 + diff s)) * P.eval (point T (3/2 + diff s)))
    (hD' : ∀ s, D' s = (P.eval (point T (-(1/2) + diff s)) * eps T e₀ (-(1/2) + diff s)) *
      (P.eval (point T (1/2 + diff s)) * eps T e₁ (1/2 + diff s))) :
    ∃ a b : RegularFunction T (Fin 2), regularEval T a 0 ≠ 0 ∧ regularEval T b 0 ≠ 0 ∧
    ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
      N' s ≠ 0 ∧ regularEval T a s * N s * D' s = regularEval T b s * N' s * D s := by
  obtain ⟨f,g,hf,hg,he⟩ := remove_root T P Q hQ hshift hrec
  obtain ⟨a,ha,ea⟩ := hf.mul (shifted_eps T e 0)
  obtain ⟨b,hb,eb⟩ := hg.mul ((shifted_eps T e₀ (-(1/2))).mul (shifted_eps T e₁ (1/2)))
  obtain ⟨U,hU,hUn,hU'⟩ := chamber T P hP (half T) (point T (3/2))
  refine ⟨a,b,ha,hb,U,hU,hUn, fun s hs => ⟨?_,?_⟩⟩
  · rw [hN', plus, plus (T := T) (3/2)]
    exact hU' s hs
  have hn : N s = P.eval (point T (3/2 + diff s)) := by
    rw [hN, hshift, half, ← plus, show 1/2 + (1 + diff s) = 3/2 + diff s by ring]
  have e₀' : point T (-(1/2) + diff s) = (half T)⁻¹ * x T s := by
    rw [plus, point_neg]
  simp only [ea, eb, zero_add]
  rw [hn, hD', hN', hD, e₀']
  linear_combination eps T e (diff s) * P.eval (point T (3/2 + diff s)) *
    eps T e₀ (-(1/2) + diff s) * P.eval (point T (1/2 + diff s)) *
    eps T e₁ (1/2 + diff s) * he s

end Langlands.Endoscopy.CoTempered.MiddleUnit
