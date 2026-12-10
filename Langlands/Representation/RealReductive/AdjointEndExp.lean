import Langlands.Representation.RealReductive.AdjointEndNormed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

/-!
# Exponentials of derivations of a complex Lie algebra

Let `L` be a finite-dimensional complex Lie algebra, with the normed algebra structures of
`AdjointEndNormed` on `Module.End ℂ L`. This module proves:

* `expAd_eq`: `expAd L X = exp (ad X)` for these structures (the topologies agree by definition);
* `exp_mul_ad`: if `D` is a derivation, then `exp D * ad a = ad (exp D a) * exp D`, that is,
  `exp D` is a Lie algebra automorphism; the function
  `t ↦ exp (-t D) * ad (exp (t D) a) * exp (t D)` has derivative `0`;
* `exp_mul_eq_of_mul_eq_zero`: if `D * R = 0`, then `exp D * R = R`;
* `mul_ad_of_forall_exp`, `mul_eq_zero_of_forall_exp`, `mul_comm_of_forall_exp`: if
  `exp (t D)` is an automorphism, fixes `R` or commutes with `C` for every real `t`, then `D` is a
  derivation, `D * R = 0` or `D` commutes with `C`; both sides are differentiated at `t = 0`.
-/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.RealReductive.AdjointEnd

section Exp

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [Module ℝ L]
  [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
/-- `expAd L X` is the exponential of `ad X` for the normed structure `normedRing`. -/
theorem expAd_eq (X : L) : expAd L X = NormedSpace.exp (LieAlgebra.ad ℂ L X) :=
  rfl

variable (L) in
/-- The real-linear map `T ↦ ad (T a)` on `Module.End ℂ L`. -/
def adEval (a : L) : Module.End ℂ L →L[ℝ] Module.End ℂ L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => LieAlgebra.ad ℂ L (T a)
      map_add' := fun S T => by rw [LinearMap.add_apply, map_add]
      map_smul' := fun r T => by
        rw [LinearMap.smul_apply, RingHom.id_apply, ← algebraMap_smul ℂ r (T a), map_smul]
        exact algebraMap_smul ℂ r _ }

theorem adEval_apply (a : L) (T : Module.End ℂ L) : adEval L a T = LieAlgebra.ad ℂ L (T a) :=
  rfl

/-- **The exponential of a derivation is a Lie algebra automorphism**:
`exp D * ad a = ad (exp D a) * exp D`. The function `t ↦ exp (-t D) * ad (exp (t D) a) * exp (t D)`
has derivative `0`. -/
theorem exp_mul_ad {D : Module.End ℂ L} (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (a : L) :
    NormedSpace.exp D * LieAlgebra.ad ℂ L a =
      LieAlgebra.ad ℂ L (NormedSpace.exp D a) * NormedSpace.exp D := by
  let E : ℝ → Module.End ℂ L := fun t => NormedSpace.exp (t • D)
  let F : ℝ → Module.End ℂ L := fun t => NormedSpace.exp (t • (-D))
  let Φ := adEval L a
  let g : ℝ → Module.End ℂ L := fun t => F t * Φ (E t) * E t
  have hder : ∀ D' : Module.End ℂ L, ∀ v : L,
      D' = D → D' * LieAlgebra.ad ℂ L v = LieAlgebra.ad ℂ L (D' v) + LieAlgebra.ad ℂ L v * D' := by
    rintro D' v rfl
    apply LinearMap.ext
    intro y
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, hD]
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hF := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-D) t
    have hE := hasDerivAt_exp_smul_const (𝕂 := ℝ) D t
    have hE' := hasDerivAt_exp_smul_const' (𝕂 := ℝ) D t
    have hΦE := Φ.hasFDerivAt.comp_hasDerivAt t hE
    have h : HasDerivAt g ((F t * -D * Φ (E t) + F t * Φ (E t * D)) * E t +
        F t * Φ (E t) * (D * E t)) t := (hF.mul hΦE).mul hE'
    convert h using 1
    have hcomm : E t * D = D * E t := ((Commute.refl D).smul_left t).exp_left.eq
    have key : D * Φ (E t) = Φ (E t * D) + Φ (E t) * D := by
      simp only [Φ, adEval_apply]
      rw [hcomm, Module.End.mul_apply]
      exact hder D (E t a) rfl
    calc (0 : Module.End ℂ L)
        = F t * (-(Φ (E t * D) + Φ (E t) * D) + Φ (E t * D) + Φ (E t) * D) * E t := by
          noncomm_ring
      _ = (F t * -D * Φ (E t) + F t * Φ (E t * D)) * E t + F t * Φ (E t) * (D * E t) := by
          rw [← key]
          noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simp only [g, F, E, Φ, adEval_apply, one_smul, zero_smul, NormedSpace.exp_zero, one_mul,
    mul_one, Module.End.one_apply] at hconst
  have hinv : NormedSpace.exp D * NormedSpace.exp (-D) = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Module.End ℂ L)
    rw [← NormedSpace.exp_add_of_commute (Commute.refl D).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp D * LieAlgebra.ad ℂ L a
      = NormedSpace.exp D * (NormedSpace.exp (-D) * LieAlgebra.ad ℂ L (NormedSpace.exp D a) *
          NormedSpace.exp D) := by rw [hconst]
    _ = LieAlgebra.ad ℂ L (NormedSpace.exp D a) * NormedSpace.exp D := by
      rw [← mul_assoc, ← mul_assoc, hinv, one_mul]

/-- If `D * R = 0`, then `exp D * R = R`. -/
theorem exp_mul_eq_of_mul_eq_zero {D R : Module.End ℂ L} (h : D * R = 0) :
    NormedSpace.exp D * R = R := by
  let f : ℝ → Module.End ℂ L := fun t => NormedSpace.exp (t • D) * R
  have hf : ∀ t, HasDerivAt f 0 t := fun t => by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D t).mul_const R
    rwa [mul_assoc, h, mul_zero] at this
  have := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  simpa only [f, one_smul, zero_smul, NormedSpace.exp_zero, one_mul] using this

/-! ## Differentiating identities along one-parameter groups -/

/-- If `exp (t D)` is a Lie algebra automorphism for every real `t`, in the form
`exp (t D) * ad a = ad (exp (t D) a) * exp (t D)`, then `D * ad a = ad (D a) + ad a * D`. -/
theorem mul_ad_of_forall_exp {D : Module.End ℂ L} {a : L}
    (h : ∀ t : ℝ, NormedSpace.exp (t • D) * LieAlgebra.ad ℂ L a =
      LieAlgebra.ad ℂ L (NormedSpace.exp (t • D) a) * NormedSpace.exp (t • D)) :
    D * LieAlgebra.ad ℂ L a = LieAlgebra.ad ℂ L (D a) + LieAlgebra.ad ℂ L a * D := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0).mul_const (LieAlgebra.ad ℂ L a)
  have h2 := ((adEval L a).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0)).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0)
  have heq : (fun t : ℝ => NormedSpace.exp (t • D) * LieAlgebra.ad ℂ L a) =
      fun t : ℝ => adEval L a (NormedSpace.exp (t • D)) * NormedSpace.exp (t • D) :=
    funext fun t => by rw [h t, adEval_apply]
  rw [heq] at h1
  have := h1.unique h2
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, Function.comp_apply, adEval_apply,
    Module.End.one_apply, mul_one] at this
  rw [this, add_comm]

/-- If `exp (t D) * R = R` for every real `t`, then `D * R = 0`. -/
theorem mul_eq_zero_of_forall_exp {D R : Module.End ℂ L}
    (h : ∀ t : ℝ, NormedSpace.exp (t • D) * R = R) : D * R = 0 := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0).mul_const R
  have heq : (fun t : ℝ => NormedSpace.exp (t • D) * R) = fun _ => R := funext h
  rw [heq] at h1
  have := h1.unique (hasDerivAt_const 0 R)
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using this

/-- If `exp (t D)` commutes with `C` for every real `t`, then `D` commutes with `C`. -/
theorem mul_comm_of_forall_exp {D C : Module.End ℂ L}
    (h : ∀ t : ℝ, NormedSpace.exp (t • D) * C = C * NormedSpace.exp (t • D)) :
    D * C = C * D := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0).mul_const C
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D 0).const_mul C
  have heq : (fun t : ℝ => NormedSpace.exp (t • D) * C) =
      fun t : ℝ => C * NormedSpace.exp (t • D) := funext h
  rw [heq] at h1
  have := h1.unique h2
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using this

end Exp

end Langlands.RealReductive.AdjointEnd
