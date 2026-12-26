import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The second-order jet of an element of a symmetric algebra

For `Φ` in the symmetric algebra of an `R`-module `M` and `R`-linear maps `a b : M →ₗ[R] A`,
`secondCoeff Φ a b` is the coefficient of `ε₁ ε₂` in the value of `Φ` at `ε₁ a + ε₂ b` in
`A[ε₁, ε₂] / (ε₁², ε₂²)`. Every `Φ` has a jet (`exists_isJet`), from which the coefficient is
seen to be bilinear and symmetric in `(a, b)` and natural in `A`; `secondForm` packages it as a
symmetric bilinear form.
-/

noncomputable section

open scoped TensorProduct

universe u v w

namespace Langlands.Algebra.SymmetricAlgebraJet

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The test algebra `A[ε₁, ε₂] / (ε₁², ε₂²)`, with outer square-zero variable `ε₂`. -/
abbrev Test (A : Type w) [CommRing A] := DualNumber (DualNumber A)

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The linear map `m ↦ ε₁ a(m) + ε₂ b(m)`. -/
def firstSecond (a b : M →ₗ[R] A) : M →ₗ[R] Test A where
  toFun m := TrivSqZeroExt.inl (TrivSqZeroExt.inr (a m)) +
    TrivSqZeroExt.inr (TrivSqZeroExt.inl (b m))
  map_add' m m' := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_smul' r m := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [Algebra.smul_def]

@[simp] theorem firstSecond_apply (a b : M →ₗ[R] A) (m : M) :
    firstSecond a b m = TrivSqZeroExt.inl (TrivSqZeroExt.inr (a m)) +
      TrivSqZeroExt.inr (TrivSqZeroExt.inl (b m)) := rfl

/-- The algebra map evaluating at `ε₁ a + ε₂ b`. -/
def taylor (a b : M →ₗ[R] A) :=
  SymmetricAlgebra.lift (R := R) (M := M) (A := Test A) (firstSecond a b)

/-- The coefficient of `ε₁ ε₂`. -/
def secondCoeff (Φ : SymmetricAlgebra R M) (a b : M →ₗ[R] A) : A :=
  (taylor a b Φ).snd.snd

/-- Pair a tensor with two linear functionals by multiplication. -/
def pair (a b : M →ₗ[R] A) : M ⊗[R] M →ₗ[R] A :=
  TensorProduct.lift ((LinearMap.mul R A).compl₁₂ a b)

@[simp] theorem pair_tmul (a b : M →ₗ[R] A) (m m' : M) : pair a b (m ⊗ₜ m') = a m * b m' := rfl

/-- A jet `(c, m, Q)`: constant term, linear term and symmetric quadratic term. -/
def IsJet (Φ : SymmetricAlgebra R M) (c : R) (m : M) (Q : M ⊗[R] M) : Prop :=
  TensorProduct.comm R M M Q = Q ∧
    ∀ (A : Type w) [CommRing A] [Algebra R A] (a b : M →ₗ[R] A),
      taylor a b Φ = TrivSqZeroExt.inl (TrivSqZeroExt.inl (algebraMap R A c) +
          TrivSqZeroExt.inr (a m)) +
        TrivSqZeroExt.inr (TrivSqZeroExt.inl (b m) + TrivSqZeroExt.inr (pair a b Q))

theorem isJet_algebraMap (r : R) :
    IsJet.{u, v, w} (algebraMap R (SymmetricAlgebra R M) r) r 0 0 := by
  refine ⟨map_zero _, fun A _ _ a b => ?_⟩
  rw [taylor, AlgHom.commutes]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem isJet_ι (m : M) : IsJet.{u, v, w} (SymmetricAlgebra.ι R M m) 0 m 0 := by
  refine ⟨map_zero _, fun A _ _ a b => ?_⟩
  rw [taylor, SymmetricAlgebra.lift_ι_apply]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp

theorem isJet_add {Φ Ψ : SymmetricAlgebra R M} {c c' : R} {m m' : M} {Q Q' : M ⊗[R] M}
    (h : IsJet.{u, v, w} Φ c m Q) (h' : IsJet.{u, v, w} Ψ c' m' Q') :
    IsJet.{u, v, w} (Φ + Ψ) (c + c') (m + m') (Q + Q') := by
  refine ⟨by rw [map_add, h.1, h'.1], fun A _ _ a b => ?_⟩
  rw [map_add, h.2, h'.2]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp

theorem isJet_mul {Φ Ψ : SymmetricAlgebra R M} {c c' : R} {m m' : M} {Q Q' : M ⊗[R] M}
    (h : IsJet.{u, v, w} Φ c m Q) (h' : IsJet.{u, v, w} Ψ c' m' Q') :
    IsJet.{u, v, w} (Φ * Ψ) (c * c') (c • m' + c' • m)
      (c • Q' + c' • Q + m ⊗ₜ m' + m' ⊗ₜ m) := by
  refine ⟨?_, fun A _ _ a b => ?_⟩
  · rw [map_add, map_add, map_add, map_smul, map_smul, h.1, h'.1, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul]
    abel
  · rw [map_mul, h.2, h'.2]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [Algebra.smul_def, map_add, map_smul] <;> ring

theorem exists_isJet (Φ : SymmetricAlgebra R M) : ∃ c m Q, IsJet.{u, v, w} Φ c m Q := by
  induction Φ using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨_, _, _, isJet_algebraMap r⟩
  | ι m => exact ⟨_, _, _, isJet_ι m⟩
  | mul Φ Ψ hΦ hΨ =>
    obtain ⟨c, m, Q, h⟩ := hΦ
    obtain ⟨c', m', Q', h'⟩ := hΨ
    exact ⟨_, _, _, isJet_mul h h'⟩
  | add Φ Ψ hΦ hΨ =>
    obtain ⟨c, m, Q, h⟩ := hΦ
    obtain ⟨c', m', Q', h'⟩ := hΨ
    exact ⟨_, _, _, isJet_add h h'⟩

theorem IsJet.secondCoeff_eq {Φ : SymmetricAlgebra R M} {c : R} {m : M} {Q : M ⊗[R] M}
    (h : IsJet.{u, v, w} Φ c m Q) (a b : M →ₗ[R] A) : secondCoeff Φ a b = pair a b Q := by
  rw [secondCoeff, h.2]
  simp

theorem pair_add_left (a a' b : M →ₗ[R] A) (Q : M ⊗[R] M) :
    pair (a + a') b Q = pair a b Q + pair a' b Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp [add_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

theorem pair_add_right (a b b' : M →ₗ[R] A) (Q : M ⊗[R] M) :
    pair a (b + b') Q = pair a b Q + pair a b' Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp [mul_add]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

theorem pair_smul_left (t : A) (a b : M →ₗ[R] A) (Q : M ⊗[R] M) :
    pair (t • a) b Q = t * pair a b Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem pair_smul_right (t : A) (a b : M →ₗ[R] A) (Q : M ⊗[R] M) :
    pair a (t • b) Q = t * pair a b Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp [mul_left_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem pair_swap (a b : M →ₗ[R] A) (Q : M ⊗[R] M) :
    pair b a Q = pair a b (TensorProduct.comm R M M Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem map_pair {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (a b : M →ₗ[R] A)
    (Q : M ⊗[R] M) :
    f (pair a b Q) = pair (f.toLinearMap ∘ₗ a) (f.toLinearMap ∘ₗ b) Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable (Φ : SymmetricAlgebra R M)

theorem secondCoeff_add_left (a a' b : M →ₗ[R] A) :
    secondCoeff Φ (a + a') b = secondCoeff Φ a b + secondCoeff Φ a' b := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, h.secondCoeff_eq, pair_add_left]

theorem secondCoeff_add_right (a b b' : M →ₗ[R] A) :
    secondCoeff Φ a (b + b') = secondCoeff Φ a b + secondCoeff Φ a b' := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, h.secondCoeff_eq, pair_add_right]

theorem secondCoeff_smul_left (t : A) (a b : M →ₗ[R] A) :
    secondCoeff Φ (t • a) b = t * secondCoeff Φ a b := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, pair_smul_left]

theorem secondCoeff_smul_right (t : A) (a b : M →ₗ[R] A) :
    secondCoeff Φ a (t • b) = t * secondCoeff Φ a b := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, pair_smul_right]

theorem secondCoeff_comm (a b : M →ₗ[R] A) : secondCoeff Φ b a = secondCoeff Φ a b := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, pair_swap, h.1]

theorem map_secondCoeff {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (a b : M →ₗ[R] A) :
    f (secondCoeff Φ a b) = secondCoeff Φ (f.toLinearMap ∘ₗ a) (f.toLinearMap ∘ₗ b) := by
  obtain ⟨c, m, Q, h⟩ := exists_isJet.{u, v, w} Φ
  rw [h.secondCoeff_eq, h.secondCoeff_eq, map_pair]

variable {N : Type*} [AddCommGroup N] [Module A N]

/-- The symmetric bilinear form `(x, y) ↦ secondCoeff Φ (κ x) (κ y)`. -/
def secondForm (κ : N →ₗ[A] M →ₗ[R] A) : LinearMap.BilinForm A N :=
  LinearMap.mk₂ A (fun x y => secondCoeff Φ (κ x) (κ y))
    (fun x x' y => by rw [map_add, secondCoeff_add_left])
    (fun t x y => by rw [map_smul, secondCoeff_smul_left, smul_eq_mul])
    (fun x y y' => by rw [map_add, secondCoeff_add_right])
    (fun t x y => by rw [map_smul, secondCoeff_smul_right, smul_eq_mul])

@[simp] theorem secondForm_apply (κ : N →ₗ[A] M →ₗ[R] A) (x y : N) :
    secondForm Φ κ x y = secondCoeff Φ (κ x) (κ y) := rfl

theorem secondForm_isSymm (κ : N →ₗ[A] M →ₗ[R] A) :
    LinearMap.BilinForm.IsSymm (secondForm Φ κ) :=
  LinearMap.BilinForm.isSymm_def.2 fun _ _ => secondCoeff_comm Φ _ _

section Linear

variable (a b : M →ₗ[R] A)

theorem secondCoeff_add (Φ Ψ : SymmetricAlgebra R M) :
    secondCoeff (Φ + Ψ) a b = secondCoeff Φ a b + secondCoeff Ψ a b := by
  simp only [secondCoeff, map_add, TrivSqZeroExt.snd_add]

theorem secondCoeff_smul (r : R) (Φ : SymmetricAlgebra R M) :
    secondCoeff (r • Φ) a b = r • secondCoeff Φ a b := by
  simp only [secondCoeff, map_smul, TrivSqZeroExt.snd_smul]

theorem secondCoeff_sum {ι : Type*} (s : Finset ι) (Φ : ι → SymmetricAlgebra R M) :
    secondCoeff (∑ i ∈ s, Φ i) a b = ∑ i ∈ s, secondCoeff (Φ i) a b := by
  simp only [secondCoeff, map_sum, TrivSqZeroExt.snd_sum]

/-- The `ε₁ ε₂`-coefficient of a product of two linear elements. -/
theorem secondCoeff_ι_mul_ι (m m' : M) :
    secondCoeff (SymmetricAlgebra.ι R M m * SymmetricAlgebra.ι R M m') a b =
      a m * b m' + a m' * b m := by
  simp only [secondCoeff, taylor, map_mul, SymmetricAlgebra.lift_ι_apply, firstSecond_apply]
  simp [TrivSqZeroExt.snd_mul]
  ring

end Linear

end Langlands.Algebra.SymmetricAlgebraJet
