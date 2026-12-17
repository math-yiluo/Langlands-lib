import Langlands.Ngo.CameralWallDescent
import Langlands.GroupScheme.Lie.AffineCoordinates
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Removing denominators of points of an affine group -/

noncomputable section
universe u v
open AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : CommRingCat.{u}} {G : GroupScheme (Spec k)} [IsAffineHom G.X.hom]
    {A T : Type u} [CommRing A] [Algebra k A] [CommRing T] [Algebra k T]

theorem affineMap_inj (f : A →ₐ[k] T) (hf : Function.Injective f) :
    Function.Injective (Lie.affineMap G f) := by
  intro x y h
  have hc := congrArg (Lie.pointCoordinates G) h
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at hc
  apply (Lie.pointCoordinates G).injective
  exact AlgHom.ext fun c => hf (DFunLike.congr_fun hc c)

private theorem lift_of_range (f : A →ₐ[k] T) (hf : Function.Injective f)
    (x : Lie.AffinePoints G T) (hx : ∀ c, Lie.pointCoordinates G x c ∈ f.range) :
    ∃ y : Lie.AffinePoints G A, Lie.affineMap G f y = x := by
  let e := AlgEquiv.ofInjective f hf
  let y := e.symm.toAlgHom.comp ((Lie.pointCoordinates G x).codRestrict f.range hx)
  refine ⟨(Lie.pointCoordinates G).symm y, ?_⟩
  apply (Lie.pointCoordinates G).injective
  rw [Lie.pointCoordinates_naturality, Equiv.apply_symm_apply]
  apply AlgHom.ext
  intro c
  exact congrArg Subtype.val (e.apply_symm_apply ⟨Lie.pointCoordinates G x c, hx c⟩)

/-- Extension after a change of coefficients implies divisibility of the
image of every numerator, provided the new localization map is injective. -/
theorem numerator {B U : Type u} [CommRing B] [Algebra k B] [CommRing U] [Algebra k U]
    (f : A →ₐ[k] T) (g : A →ₐ[k] B) (h : T →ₐ[k] U) (i : B →ₐ[k] U)
    (hi : Function.Injective i) (he : ∀ a, h (f a) = i (g a))
    {x : Lie.AffinePoints G T} {y : Lie.AffinePoints G B}
    (hy : Lie.affineMap G i y = Lie.affineMap G h x)
    (c : Lie.coordinateAlgebra G) (a d : A)
    (ha : Lie.pointCoordinates G x c * f d = f a) : g d ∣ g a := by
  have eq := congrArg (Lie.pointCoordinates G) hy
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at eq
  have heq : i (Lie.pointCoordinates G y c) = h (Lie.pointCoordinates G x c) :=
    DFunLike.congr_fun eq c
  refine ⟨Lie.pointCoordinates G y c, hi ?_⟩
  rw [map_mul, heq, ← he, ← he, mul_comm, ← map_mul, ha]

section Away

variable [Algebra A T] [IsScalarTower k A T]

/-- To extend an affine point, clear the powers of `d` in its coordinates. -/
theorem lift_away (d : A) [IsLocalization.Away d T] (hf : Function.Injective (algebraMap A T))
    (x : Lie.AffinePoints G T)
    (hx : ∀ (c : Lie.coordinateAlgebra G) (n : ℕ) (a : A),
      Lie.pointCoordinates G x c * algebraMap A T (d ^ n) = algebraMap A T a → d ^ n ∣ a) :
    ∃ y : Lie.AffinePoints G A, Lie.affineMap G (IsScalarTower.toAlgHom k A T) y = x := by
  apply lift_of_range _ hf
  intro c
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj d (Lie.pointCoordinates G x c)
  rw [← map_pow] at ha
  obtain ⟨b, hb⟩ := hx c n a ha
  refine ⟨b, ?_⟩
  change algebraMap A T b = _
  apply ((IsLocalization.Away.algebraMap_isUnit d (S := T)).pow n).mul_right_cancel
  rw [← map_pow, ha, ← map_mul, mul_comm, ← hb]

end Away

section Flat

variable {R : Type u} [CommRing R]

theorem away_injective [IsDomain R] [Algebra R A] [Module.Flat R A] (d : R) (hd : d ≠ 0)
    (T : Type u) [CommRing T] [Algebra A T] [IsLocalization.Away (algebraMap R A d) T] :
    Function.Injective (algebraMap A T) := by
  have h : algebraMap R A d ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff]
    constructor <;> intro a ha <;>
      apply Module.Flat.isSMulRegular_of_isRegular (M := A) (isRegular_iff_ne_zero.mpr hd) <;>
      simpa only [Algebra.smul_def, mul_zero, zero_mul, mul_comm] using ha
  exact IsLocalization.injective T (Submonoid.powers_le.mpr h)

end Flat
end Langlands.Ngo.Cameral.Wall
