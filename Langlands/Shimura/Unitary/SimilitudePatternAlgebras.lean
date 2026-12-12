import Langlands.LinearAlgebra.MatrixPatternProduct
import Langlands.Shimura.Unitary.Involution

/-! # Involution-stable matrix patterns -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Restriction to a subalgebra preserved by the involution. -/
def restrictTo (σ : AlgebraInvolution R A) (B : Subalgebra R A)
    (hB : ∀ x ∈ B, σ x ∈ B) : AlgebraInvolution R B where
  linear := (σ.linear.comp B.val.toLinearMap).codRestrict B.toSubmodule
    (fun x => hB x.val x.property)
  map_one := Subtype.ext σ.apply_one
  map_mul x y := Subtype.ext (σ.apply_mul x.val y.val)
  involutive x := Subtype.ext (σ.apply_apply x.val)

@[simp] theorem restrictTo_val (σ : AlgebraInvolution R A) (B : Subalgebra R A)
    (hB : ∀ x ∈ B, σ x ∈ B) (x : B) : (σ.restrictTo B hB x).val = σ x.val := rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.MatrixPattern

open Shimura

variable {R : Type*} [CommRing R] {W I : Type*} [Fintype I] [DecidableEq I]
  {E : W → Type*} [∀ w, Ring (E w)] [∀ w, Algebra R (E w)]
  {p : W → I → I → Prop} {hdiag : ∀ w i, p w i i}
  {htrans : ∀ w ⦃i j k⦄, p w i j → p w j k → p w i k}

/-- Reversal and transposition preserve a supported matrix algebra whenever they preserve its
entry relations in the conjugate coefficient factors. -/
theorem piSubalgebra_preserved
    (σ : AlgebraInvolution R (∀ w, Matrix I I (E w))) (bar : W → W) (rev : I → I)
    (c : ∀ w, E (bar w) →+* E w)
    (he : ∀ x w i j, σ x w i j = c w (x (bar w) (rev j) (rev i)))
    (hp : ∀ w i j, p (bar w) (rev j) (rev i) → p w i j) :
    ∀ x ∈ piSubalgebra R E p hdiag htrans, σ x ∈ piSubalgebra R E p hdiag htrans := by
  intro x hx
  have hx' := (mem_piSubalgebra R E p hdiag htrans x).mp hx
  refine (mem_piSubalgebra R E p hdiag htrans (σ x)).mpr ?_
  intro w i j hij
  rw [he, hx' (bar w) (rev j) (rev i) (fun h => hij (hp w i j h)), map_zero]

/-- Families of diagonal matrices with the coefficient algebras inherited factorwise. -/
abbrev piDiagonal : Subalgebra R (∀ w, Matrix I I (E w)) :=
  piSubalgebra R E (fun _ i j => i = j) (fun _ _ => rfl) (by
    intro _ _ _ _ h₁ h₂
    exact h₁.trans h₂)

private def piDiagonalLinear :
    piSubalgebra R E p hdiag htrans →ₗ[R] (piDiagonal : Subalgebra R (∀ w, Matrix I I (E w))) :=
  (piEntryProjection R E (fun _ i j => i = j) (fun _ _ => rfl)
    (by intro _ _ _ _ h₁ h₂; exact h₁.trans h₂)).comp
      (piSubalgebra R E p hdiag htrans).val.toLinearMap

private theorem piDiagonalLinear_apply (x : piSubalgebra R E p hdiag htrans) (w : W) (i j : I) :
    (piDiagonalLinear x).val w i j = if i = j then x.val w i i else 0 := by
  change dite (i = j) (fun _ => x.val w i j) (fun _ => 0) = _
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl, ite_eq_left rfl]
  · rw [dite_eq_right h, ite_eq_right h]

private theorem diag_mul (hanti : ∀ w ⦃i j⦄, p w i j → p w j i → i = j)
    (x y : piSubalgebra R E p hdiag htrans) (w : W) (i : I) :
    (x.val w * y.val w) i i = x.val w i i * y.val w i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  intro j hj
  have hx := (mem_piSubalgebra R E p hdiag htrans x.val).mp x.property
  have hy := (mem_piSubalgebra R E p hdiag htrans y.val).mp y.property
  by_cases h : p w i j
  · rw [hy w j i (fun h' => hj (hanti w h h').symm), mul_zero]
  · rw [hx w i j h, zero_mul]

/-- Diagonal projection is multiplicative when two opposite entries of the pattern can
both occur only on the diagonal. -/
def piDiagonalProjection (hanti : ∀ w ⦃i j⦄, p w i j → p w j i → i = j) :
    piSubalgebra R E p hdiag htrans →ₐ[R] (piDiagonal : Subalgebra R (∀ w, Matrix I I (E w))) :=
  AlgHom.ofLinearMap piDiagonalLinear
    (piEntryProjection_val R E _ _ _ (1 : (piDiagonal : Subalgebra R (∀ w, Matrix I I (E w)))))
    (fun x y => by
      apply Subtype.ext
      funext w
      ext i j
      change (piDiagonalLinear (x * y)).val w i j =
        ((piDiagonalLinear x).val w * (piDiagonalLinear y).val w) i j
      rw [piDiagonalLinear_apply, Matrix.mul_apply, Fintype.sum_eq_single i]
      · simp only [piDiagonalLinear_apply]
        by_cases h : i = j
        · subst j
          simpa using diag_mul hanti x y w i
        · simp only [ite_eq_right h, mul_zero]
      · intro k hk
        rw [piDiagonalLinear_apply, ite_eq_right (Ne.symm hk), zero_mul])

@[simp] theorem piDiagonalProjection_apply
    (hanti : ∀ w ⦃i j⦄, p w i j → p w j i → i = j)
    (x : piSubalgebra R E p hdiag htrans) (w : W) (i j : I) :
    (piDiagonalProjection hanti x).val w i j = if i = j then x.val w i i else 0 :=
  piDiagonalLinear_apply x w i j

/-- The diagonal projection commutes with adjoints expressed by entry conjugation and reversal. -/
theorem piDiagonalProjection_equivariant
    (σ : AlgebraInvolution R (∀ w, Matrix I I (E w))) (bar : W → W) (rev : I → I)
    (hrev : Function.Injective rev) (c : ∀ w, E (bar w) →+* E w)
    (he : ∀ x w i j, σ x w i j = c w (x (bar w) (rev j) (rev i)))
    (hp : ∀ w i j, p (bar w) (rev j) (rev i) → p w i j)
    (hanti : ∀ w ⦃i j⦄, p w i j → p w j i → i = j)
    (x : piSubalgebra R E p hdiag htrans) :
    piDiagonalProjection hanti
        (σ.restrictTo _ (piSubalgebra_preserved σ bar rev c he hp) x) =
      σ.restrictTo _
        (piSubalgebra_preserved σ bar rev c he (fun _ _ _ h => (hrev h).symm))
        (piDiagonalProjection hanti x) := by
  apply Subtype.ext
  funext w
  ext i j
  rw [piDiagonalProjection_apply, AlgebraInvolution.restrictTo_val,
    AlgebraInvolution.restrictTo_val, he, he, piDiagonalProjection_apply]
  by_cases h : i = j
  · subst j
    simp
  · have hr : rev j ≠ rev i := fun heq => h (hrev heq).symm
    simp [h, hr]

end Langlands.MatrixPattern
