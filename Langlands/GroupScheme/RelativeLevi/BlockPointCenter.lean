import Langlands.GroupScheme.RelativeLevi.BlockPointModel
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # The centre in block coordinates -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {J : Type} {n : ℕ} {d : J → Fin n → ℕ}

namespace BlockCoordinates

variable {A : Type u} [CommRing A]

/-- The diagonal entries are constant on each block. Multipliers are unrestricted. -/
def BlockScalar (d : J → Fin n → ℕ) (x : Data J n A) : Prop :=
  (∀ a i j, i ≠ j → x.1 a i j = 0) ∧ (∀ a i j, d a i = d a j → x.1 a i i = x.1 a j j)

theorem BlockScalar.map {B : Type u} [CommRing B] (f : A →+* B) {x : Data J n A}
    (h : BlockScalar d x) : BlockScalar d ((fun a => (x.1 a).map f), f ∘ x.2) := by
  constructor
  · intro a i j hij
    exact (congrArg f (h.1 a i j hij)).trans (map_zero f)
  · intro a i j hij
    exact congrArg f (h.2 a i j hij)

theorem BlockScalar.commute {x y : Data J n A} (h : BlockScalar d x) (hy : Supported d y) :
    Commute x y := by
  change x * y = y * x
  apply Prod.ext
  · funext a
    change x.1 a * y.1 a = y.1 a * x.1 a
    have hx : x.1 a = Matrix.diagonal (fun i => x.1 a i i) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · rw [diagonal_apply_ne _ hij, h.1 a i j hij]
    rw [hx]
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : d a i = d a j
    · rw [h.2 a i j hij, mul_comm]
    · rw [hy a i j hij, mul_zero, zero_mul]
  · exact mul_comm x.2 y.2

private def shear (d : J → Fin n → ℕ) (i j : Fin n) (r : A) : Data J n A :=
  (fun a => if d a i = d a j then transvection i j r else 1, 1)

private theorem shear_supported (d : J → Fin n → ℕ) (i j : Fin n) (r : A) :
    Supported d (shear d i j r) := by
  intro a k l h
  have hkl : k ≠ l := ne_of_apply_ne _ h
  by_cases h₁ : d a i = d a j
  · have h₂ : ¬ (i = k ∧ j = l) := by rintro ⟨rfl,rfl⟩; exact h h₁
    simp [shear, h₁, transvection, one_apply, hkl, h₂]
  · simp [shear, h₁, one_apply, hkl]

private theorem shear_mul (d : J → Fin n → ℕ) {i j : Fin n} (hij : i ≠ j)
    {r s : A} (h : r + s = 0) : shear d i j r * shear d i j s = 1 := by
  apply Prod.ext
  · funext a
    by_cases h₁ : d a i = d a j <;>
      simp [shear, h₁, transvection_mul_transvection_same i j hij, h]
  · exact one_mul _

private def shearUnit (d : J → Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) : (Data J n A)ˣ :=
  ⟨shear d i j 1, shear d i j (-1), shear_mul d hij (add_neg_cancel _),
    shear_mul d hij (neg_add_cancel _)⟩

/-- Transvections inside the blocks detect scalar matrices even over rings with zero divisors. -/
theorem blockScalar_of_commute {x : Data J n A} (hx : Supported d x)
    (h : ∀ y : (Data J n A)ˣ, Supported d y.val → Supported d y.inv → Commute x y.val) :
    BlockScalar d x := by
  have hc (a : J) (i j : Fin n) (hij : i ≠ j) (he : d a i = d a j) :
      x.1 a * transvection i j 1 = transvection i j 1 * x.1 a := by
    have e := (h (shearUnit d hij) (shear_supported _ _ _ _) (shear_supported _ _ _ _)).eq
    simpa [shearUnit, shear, he] using congrArg (fun z : Data J n A => z.1 a) e
  constructor
  · intro a i j hij
    by_cases he : d a i = d a j
    · have h₁ := congrArg (fun M => M i i) (hc a j i hij.symm he.symm)
      simpa [transvection_mul_apply_of_ne _ _ _ _ hij] using h₁
    · exact hx a i j he
  · intro a i j he
    by_cases hij : i = j
    · subst j; rfl
    · simpa using congrArg (fun M => M i j) (hc a i j hij he)

end BlockCoordinates

open BlockCoordinates

/-- The full functorial centre, tested in a system of block coordinates. -/
theorem BlockPointModel.mem_center_iff {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    (C : BlockPointModel d G) {V : Over (Spec R)} (x : V ⟶ G.X) :
    x ∈ (center G).carrier V ↔ BlockScalar d (C.coord V x) := by
  constructor
  · intro hx
    apply blockScalar_of_commute (C.supported V x)
    intro y hy hy'
    obtain ⟨z,hz⟩ := C.lift V y hy hy'
    rw [← hz]
    exact (commute_of_mem_center hx z).map (C.coord V)
  · intro hx
    rw [mem_center]
    intro U f y
    apply C.faithful U
    rw [map_mul, map_mul, C.restrict]
    exact ((hx.map f.left.appTop.hom).commute (C.supported U y)).eq

end Langlands.GroupScheme
