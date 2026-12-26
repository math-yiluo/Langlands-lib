import Langlands.Endoscopy.Parameter.LocalGL
import Langlands.Weil.Archimedean

/-! # Homomorphisms out of the real Weil group from their restriction to `ℂˣ` -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter

theorem eq_ofComplex (w : RealWeil) (hw : w.parity = false) :
    w = RealWeil.ofComplex w.complexPart :=
  RealWeil.ext rfl hw

theorem eq_ofComplex_mul_j (w : RealWeil) (hw : w.parity = true) :
    w = RealWeil.ofComplex w.complexPart * RealWeil.j := by
  apply RealWeil.ext
  · change w.complexPart = w.complexPart * 1 * 1
    rw [mul_one, mul_one]
  · exact hw

section Lift

variable {G : Type*} [Group G]

/-- The homomorphism `z j^b ↦ ρ(z) J^b` of `W_ℝ`, for `J ρ(z) J⁻¹ = ρ(z̄)` and `J² = ρ(-1)`. -/
def weilLift (ρ : ComplexWeil →* G) (J : G) (hconj : ∀ z, J * ρ z = ρ (star z) * J)
    (hsq : J * J = ρ (-1)) : RealWeil →* G where
  toFun w := ρ w.complexPart * (if w.parity then J else 1)
  map_one' := by
    change ρ 1 * (if false = true then J else 1) = 1
    simp
  map_mul' := by
    intro x y
    obtain ⟨z, a⟩ := x
    obtain ⟨w, b⟩ := y
    change ρ (z * (if a then star w else w) * (if a && b then -1 else 1)) *
        (if Bool.xor a b then J else 1) = (ρ z * if a then J else 1) * (ρ w * if b then J else 1)
    have h2 : J * (ρ w * J) = ρ (star w) * ρ (-1) := by
      rw [← mul_assoc, hconj, mul_assoc, hsq]
    cases a <;> cases b
    · simp
    · simp [map_mul, mul_assoc]
    · simp [map_mul, mul_assoc, hconj]
    · show ρ (z * star w * -1) * 1 = (ρ z * J) * (ρ w * J)
      simp only [mul_one, map_mul, mul_assoc, h2]

variable (ρ : ComplexWeil →* G) (J : G) (hconj : ∀ z, J * ρ z = ρ (star z) * J)
  (hsq : J * J = ρ (-1))

@[simp]
theorem weilLift_ofComplex (z : ComplexWeil) :
    weilLift ρ J hconj hsq (RealWeil.ofComplex z) = ρ z := by
  change ρ z * (if false = true then J else 1) = ρ z
  simp

@[simp]
theorem weilLift_j : weilLift ρ J hconj hsq RealWeil.j = J := by
  change ρ 1 * (if true = true then J else 1) = J
  simp

end Lift

theorem j_pow_four : RealWeil.j ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, RealWeil.j_sq, ← map_mul]
  rw [show (-1 : ComplexWeil) * -1 = 1 by simp, map_one]

private theorem isSemisimple_of_pow_eq_one {N : ℕ} (g : ComplexGL N) (n : ℕ) (hn : n ≠ 0)
    (h : g ^ n = 1) : Module.End.IsSemisimple (Matrix.toLin' g.val) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ n -
    Polynomial.C 1)
  · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn)
      one_ne_zero).squarefree
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← Matrix.toLin'_pow,
      ← Units.val_pow_eq_pow_val, h, Units.val_one, Matrix.toLin'_one, map_one]
    exact sub_eq_zero.mpr rfl

/-- A homomorphism of `W_ℝ` that is semisimple on `ℂˣ` is semisimple. -/
theorem semisimpleOnWeil_of_complex {N : ℕ} (f : RealWeil →* ComplexGL N)
    (h : ∀ z, Module.End.IsSemisimple (Matrix.toLin' (f (RealWeil.ofComplex z)).val)) :
    SemisimpleOnWeil f := by
  intro w
  cases hw : w.parity with
  | false => rw [eq_ofComplex w hw]; exact h _
  | true =>
    obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 2 = (w.complexPart : ℂ) :=
      ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact w.complexPart.ne_zero (by simpa using hv.symm)
    let u : ComplexWeil := Units.mk0 v hv0
    let a : ComplexWeil := u * star u
    let X : RealWeil := RealWeil.ofComplex u * RealWeil.j * (RealWeil.ofComplex u)⁻¹
    have hX : X ^ 4 = 1 := by
      change (MulAut.conj (RealWeil.ofComplex u) RealWeil.j) ^ 4 = 1
      rw [← map_pow, j_pow_four, map_one]
    have hsa : star a = a := by
      change star (u * star u) = u * star u
      rw [star_mul, star_star, mul_comm]
    have c1 : Commute (RealWeil.ofComplex a) (RealWeil.ofComplex u) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    have c2 : Commute (RealWeil.ofComplex a) RealWeil.j := by
      rw [Commute, SemiconjBy, RealWeil.j_mul_ofComplex, hsa]
    have hcomm : Commute (RealWeil.ofComplex a) X := (c1.mul_right c2).mul_right c1.inv_right
    have hw' : w = RealWeil.ofComplex a * X := by
      rw [eq_ofComplex_mul_j w hw]
      change _ = RealWeil.ofComplex a * (RealWeil.ofComplex u * RealWeil.j *
          (RealWeil.ofComplex u)⁻¹)
      rw [← map_inv, mul_assoc (RealWeil.ofComplex u), RealWeil.j_mul_ofComplex, ← mul_assoc,
        ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      apply Units.ext
      change (w.complexPart : ℂ) = v * (starRingEnd ℂ) v * v * (starRingEnd ℂ) v⁻¹
      rw [← hv, map_inv₀]
      have : (starRingEnd ℂ) v ≠ 0 := by simpa using hv0
      field_simp
    rw [hw', map_mul, Units.val_mul, Matrix.toLin'_mul]
    apply Module.End.IsSemisimple.mul_of_commute
    · exact ((hcomm.map f).units_val).map
        (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _)
    · exact h a
    · exact isSemisimple_of_pow_eq_one (f X) 4 (by norm_num) (by rw [← map_pow, hX, map_one])

/-- A homomorphism of `W_ℝ` that is bounded on `ℂˣ` is bounded. -/
theorem boundedOnWeil_of_complex {N : ℕ} (f : RealWeil →* ComplexGL N)
    (h : BoundedOnWeil (fun z : ComplexWeil => f (RealWeil.ofComplex z))) : BoundedOnWeil f := by
  let K := closure (Set.range fun z : ComplexWeil => f (RealWeil.ofComplex z))
  have hK : IsCompact K := h
  have hK' : IsCompact (K ∪ (fun g => g * f RealWeil.j) '' K) :=
    hK.union (hK.image (continuous_id.mul continuous_const))
  refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
  rintro _ ⟨w, rfl⟩
  cases hw : w.parity with
  | false =>
    left
    exact subset_closure ⟨w.complexPart, by
      show f (RealWeil.ofComplex w.complexPart) = f w
      rw [← eq_ofComplex w hw]⟩
  | true =>
    right
    refine ⟨f (RealWeil.ofComplex w.complexPart), subset_closure ⟨_, rfl⟩, ?_⟩
    change f (RealWeil.ofComplex w.complexPart) * f RealWeil.j = f w
    rw [← map_mul, ← eq_ofComplex_mul_j w hw]

/-- Continuity of a homomorphism of `W_ℝ` follows from continuity on `ℂˣ`. -/
theorem continuous_of_complex {X : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    (f : RealWeil →* X) (h : Continuous fun z : ComplexWeil => f (RealWeil.ofComplex z)) :
    Continuous f := by
  have hc : IsClopen {w : RealWeil | w.parity = true} :=
    (isClopen_discrete {true}).preimage RealWeil.continuous_parity
  have e : (f : RealWeil → X) = fun w => if w.parity = true then
      f (RealWeil.ofComplex w.complexPart) * f RealWeil.j else
      f (RealWeil.ofComplex w.complexPart) := by
    funext w
    cases hw : w.parity with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [← eq_ofComplex w hw]
    | true => simp only [↓reduceIte]; rw [← map_mul, ← eq_ofComplex_mul_j w hw]
  rw [e]
  have h1 := h.comp RealWeil.continuous_complexPart
  exact Continuous.if (by simp [hc.frontier_eq]) (h1.mul continuous_const) h1

end Langlands.Endoscopy.Real.TemperedParameter
