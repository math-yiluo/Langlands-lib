import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A simple generator in the localized Weyl basis

At a regular parameter tuple, Waldspurger V.3(2) gives the matrix of
`Tᵢ + 1` as `(1 + S) D`, with `S` acting by left translation by the
simple reflection and `D` the corresponding right coefficient. The
two entries of `D` exchanged by `S` sum to `q + 1`. This gives the
quadratic relation and the right sign identity used in V.4(3).
-/

namespace Langlands.BaseChange.CyclicSteinbergSimpleGenerator

variable {α k : Type*} [DecidableEq α] [Field k]

local notation "W" => Equiv.Perm α

/-- The value of the right coefficient in column `t` of the Weyl basis. -/
def simpleCoefficient (q : k) (χ : α → k) (i j : α) (t : W) : k :=
  (χ (t⁻¹ i) - q * χ (t⁻¹ j)) / (χ (t⁻¹ i) - χ (t⁻¹ j))

theorem simpleCoefficient_add_swap (q : k) {χ : α → k} (hχ : Function.Injective χ)
    {i j : α} (hij : i ≠ j) (t : W) :
    simpleCoefficient q χ i j t + simpleCoefficient q χ i j (Equiv.swap i j * t) =
      q + 1 := by
  have h : χ (t⁻¹ i) ≠ χ (t⁻¹ j) := fun he => hij ((t⁻¹).injective (hχ he))
  simp only [simpleCoefficient, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  ring

variable [Fintype α]

/-- Left translation by the coordinate transposition in the Weyl basis. -/
def swapMatrix (i j : α) : Matrix W W k :=
  (Equiv.mulLeft (Equiv.swap i j)).permMatrix k

/-- The simple Hecke generator given by Waldspurger's V.3(2) in this basis. -/
noncomputable def simpleGenerator (q : k) (χ : α → k) (i j : α) : Matrix W W k :=
  (1 + swapMatrix i j) * Matrix.diagonal (simpleCoefficient q χ i j) - 1

theorem swapMatrix_mul_self (i j : α) :
    (swapMatrix i j : Matrix W W k) * swapMatrix i j = 1 := by
  rw [swapMatrix, ← Matrix.permMatrix_mul, ← Equiv.mulLeft_mul, Equiv.swap_mul_self,
    Equiv.mulLeft_one, Matrix.permMatrix_one]

theorem diagonal_mul_swapMatrix (i j : α) (d : W → k) :
    Matrix.diagonal d * swapMatrix i j =
      swapMatrix i j * Matrix.diagonal (fun t => d (Equiv.swap i j * t)) := by
  ext p t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : Equiv.swap i j * p = t
  · have hp : Equiv.swap i j * t = p := by
      rw [← h, Equiv.swap_mul_self_mul]
    rw [hp]
    simp [swapMatrix, PEquiv.toMatrix_apply, h]
  · simp [swapMatrix, PEquiv.toMatrix_apply, h]

theorem one_add_swapMatrix_mul_diagonal_mul_one_add_swapMatrix (q : k) {χ : α → k}
    (hχ : Function.Injective χ) {i j : α} (hij : i ≠ j) :
    (1 + swapMatrix i j) * Matrix.diagonal (simpleCoefficient q χ i j) *
      (1 + swapMatrix i j) = (q + 1) • (1 + swapMatrix i j) := by
  let S : Matrix W W k := swapMatrix i j
  let d := simpleCoefficient q χ i j
  let D := Matrix.diagonal d
  let D' := Matrix.diagonal (fun t => d (Equiv.swap i j * t))
  change (1 + S) * D * (1 + S) = (q + 1) • (1 + S)
  have hS : (1 + S) * S = 1 + S := by
    rw [add_mul, one_mul, swapMatrix_mul_self, add_comm]
  have hDS : D * S = S * D' := diagonal_mul_swapMatrix i j d
  have hD : D + D' = (q + 1) • (1 : Matrix W W k) := by
    dsimp only [D, D']
    rw [Matrix.diagonal_add, Matrix.smul_one_eq_diagonal]
    congr 1
    funext t
    exact simpleCoefficient_add_swap q hχ hij t
  calc
    (1 + S) * D * (1 + S) = (1 + S) * D + ((1 + S) * S) * D' := by
      simp only [mul_assoc, mul_add, mul_one, hDS]
    _ = (1 + S) * (D + D') := by rw [hS, mul_add]
    _ = (q + 1) • (1 + S) := by rw [hD, Matrix.mul_smul, mul_one]

/-- The factor on the right kills `q - Tᵢ` in the regular Weyl model. -/
theorem q_sub_simpleGenerator_mul_one_add_swapMatrix (q : k) {χ : α → k}
    (hχ : Function.Injective χ) {i j : α} (hij : i ≠ j) :
    (q • 1 - simpleGenerator q χ i j) * (1 + swapMatrix i j) = 0 := by
  have h : q • (1 : Matrix W W k) + 1 = (q + 1) • 1 := by rw [add_smul, one_smul]
  rw [simpleGenerator, sub_sub_eq_add_sub, h, sub_mul, Matrix.smul_mul, one_mul,
    one_add_swapMatrix_mul_diagonal_mul_one_add_swapMatrix q hχ hij, sub_self]

/-- Right multiplication by the simple reflection negates the rank-one sign factor. -/
theorem one_sub_inv_smul_simpleGenerator_mul_swapMatrix {q : k} (hq : q ≠ 0) {χ : α → k}
    (hχ : Function.Injective χ) {i j : α} (hij : i ≠ j) :
    (1 - q⁻¹ • simpleGenerator q χ i j) * swapMatrix i j =
      -(1 - q⁻¹ • simpleGenerator q χ i j) := by
  have h : (1 - q⁻¹ • simpleGenerator q χ i j) * (1 + swapMatrix i j) = 0 := by
    have he := congrArg (fun M : Matrix W W k => q⁻¹ • M)
      (q_sub_simpleGenerator_mul_one_add_swapMatrix q hχ hij)
    simpa only [smul_zero, ← Matrix.smul_mul, smul_sub, smul_smul, inv_mul_cancel₀ hq,
      one_smul] using he
  rw [mul_add, mul_one, add_comm, add_eq_zero_iff_eq_neg] at h
  exact h

/-- The quadratic relation in the regular Weyl model. -/
theorem simpleGenerator_quadratic (q : k) {χ : α → k} (hχ : Function.Injective χ)
    {i j : α} (hij : i ≠ j) :
    (q • 1 - simpleGenerator q χ i j) * (simpleGenerator q χ i j + 1) = 0 := by
  conv_lhs =>
    arg 2
    rw [simpleGenerator, sub_add_cancel]
  rw [← mul_assoc, q_sub_simpleGenerator_mul_one_add_swapMatrix q hχ hij, zero_mul]

end Langlands.BaseChange.CyclicSteinbergSimpleGenerator

namespace Langlands.BaseChange

open CyclicSteinbergSimpleGenerator

universe u v

/-- Quadratic and right sign identities for the simple generator in the localized Weyl basis. -/
def CyclicSteinbergSimpleGeneratorStatement : Prop :=
  ∀ (α : Type u) [Fintype α] [DecidableEq α] (k : Type v) [Field k]
    (q : k) (χ : α → k) (i j : α), Function.Injective χ → i ≠ j →
    let T := simpleGenerator q χ i j
    let S : Matrix (Equiv.Perm α) (Equiv.Perm α) k := swapMatrix i j
    (q • 1 - T) * (1 + S) = 0 ∧
      (q • 1 - T) * (T + 1) = 0 ∧
      (q ≠ 0 → (1 - q⁻¹ • T) * S = -(1 - q⁻¹ • T))

theorem cyclicSteinbergSimpleGenerator : CyclicSteinbergSimpleGeneratorStatement :=
  fun _ _ _ _ _ q _ _ _ hχ hij =>
    ⟨q_sub_simpleGenerator_mul_one_add_swapMatrix q hχ hij,
      simpleGenerator_quadratic q hχ hij,
      fun hq => one_sub_inv_smul_simpleGenerator_mul_swapMatrix hq hχ hij⟩

end Langlands.BaseChange
