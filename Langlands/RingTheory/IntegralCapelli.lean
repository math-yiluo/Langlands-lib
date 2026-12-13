import Langlands.RingTheory.CapelliSimpleModule
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Integral transfer for Capelli identities -/

noncomputable section

namespace Langlands

open Module Function

variable {J R K L A B : Type*} [Ring R] [Field K] [Field L]
    [Ring A] [Algebra K A] [Ring B] [Algebra L B] {n : ℕ}

/-- The integral alternating word evaluated in a ring. -/
def capelliWord (l r x : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
    (List.ofFn fun i => l i * x (σ i) * r i).prod

theorem map_capelliWord (K : Type*) [Field K] {C : Type*} [Ring C] [Algebra K C]
    (f : R →+* C) (l r x : Fin n → R) :
    f (capelliWord l r x) = capelli K (f ∘ l) (f ∘ r) (f ∘ x) := by
  simp only [capelliWord, capelli_apply, map_sum, map_zsmul, map_list_prod, List.map_ofFn,
    Function.comp_def, map_mul]

private theorem multilinear_vanish (v : Basis J K A)
    (f : MultilinearMap K (fun _ : Fin n => A) A)
    (h : ∀ t : Fin n → J, f (v ∘ t) = 0) (x : Fin n → A) : f x = 0 := by
  have hf : f = 0 := Basis.ext_multilinear (ιM := fun _ => J) (fun _ => v) h
  rw [hf]; rfl

private def capelliLeft (K : Type*) [Field K] {C : Type*} [Ring C] [Algebra K C]
    (r x : Fin n → C) : MultilinearMap K (fun _ : Fin n => C) C :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
    (MultilinearMap.mkPiAlgebraFin K n C).compLinearMap
      (fun i => (LinearMap.mulRight K (r i)).comp (LinearMap.mulRight K (x (σ i))))

private def capelliRight (K : Type*) [Field K] {C : Type*} [Ring C] [Algebra K C]
    (l x : Fin n → C) : MultilinearMap K (fun _ : Fin n => C) C :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
    (MultilinearMap.mkPiAlgebraFin K n C).compLinearMap
      (fun i => LinearMap.mulLeft K (l i * x (σ i)))

theorem hasCapelliIdentity_of_basis (v : Basis J K A)
    (h : ∀ a b c : Fin n → J, capelli K (v ∘ a) (v ∘ b) (v ∘ c) = 0) :
    HasCapelliIdentity K A n := by
  have hl (l r x : Fin n → A) : capelli K l r x = capelliLeft K r x l := by
    simp only [capelli_apply, capelliLeft, sum_apply, smul_apply]
    rfl
  have hr (l r x : Fin n → A) : capelli K l r x = capelliRight K l x r := by
    simp only [capelli_apply, capelliRight, sum_apply, smul_apply]
    rfl
  intro l r x
  rw [hl]
  apply multilinear_vanish v
  intro a
  rw [← hl, hr]
  apply multilinear_vanish v
  intro b
  rw [← hr]
  exact multilinear_vanish v (capelli K (v ∘ a) (v ∘ b)).toMultilinearMap (h a b) x

/-- Transfer along an integral form, provided its image contains a basis. -/
theorem HasCapelliIdentity.of_integral (h : HasCapelliIdentity K A n)
    (j : R →+* A) (hj : Injective j) (k : R →+* B)
    (v : Basis J L B) (b : J → R) (hb : ∀ i, k (b i) = v i) :
    HasCapelliIdentity L B n := by
  apply hasCapelliIdentity_of_basis v
  intro l r x
  have hw : capelliWord (b ∘ l) (b ∘ r) (b ∘ x) = 0 := by
    apply hj
    rw [map_capelliWord K, h, map_zero]
  have he := congrArg k hw
  rw [map_capelliWord L, map_zero] at he
  simpa only [Function.comp_def, hb] using he

theorem hasCapelliIdentity_matrix (K : Type*) [Field K] {m : ℕ} (hm : m * m < n) :
    HasCapelliIdentity K (Matrix (Fin m) (Fin m) K) n := by
  apply hasCapelliIdentity_of_basis (Matrix.stdBasis K _ _)
  intro l r x
  apply AlternatingMap.map_eq_zero_of_not_injective
  intro hi
  have hx := Fintype.card_le_of_injective x (Injective.of_comp hi)
  exact hm.not_ge (by simpa using hx)

/-- A separating family of matrix representations of bounded size gives
an alternating identity with one more slot than the maximal matrix dimension. -/
theorem hasCapelliIdentity_of_matrix_separation {d : ℕ}
    (h : ∀ a : A, (∀ m ≤ d, ∀ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K, φ a = 0) → a = 0) :
    HasCapelliIdentity K A (d*d+1) := by
  intro l r x
  apply h
  intro m hm φ
  rw [map_capelli]
  exact hasCapelliIdentity_matrix K (Nat.lt_succ_of_le (Nat.mul_le_mul hm hm)) _ _ _

end Langlands
