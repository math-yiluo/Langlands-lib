import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Toral coordinates, Weyl invariants and the root discriminant

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.1 and 1.10,
printed pp. 8–9 and 20. We work on the full character lattice of a split torus.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo

variable (R : Type u) [CommRing R]

section Algebra

variable (X : Type v) [AddCommGroup X]

/-- Polynomial functions on the split toral Lie algebra in lattice coordinates. -/
abbrev toralAlgebra := SymmetricAlgebra R (R ⊗[ℤ] X)

variable {X} {X' : Type w} [AddCommGroup X']

/-- The linear function corresponding to the differential of a character. -/
def toralLinear (x : X) : toralAlgebra R X :=
  SymmetricAlgebra.ι R _ (1 ⊗ₜ[ℤ] x)

/-- Extend a map of character lattices to polynomial functions. -/
def toralMap (f : X →ₗ[ℤ] X') : toralAlgebra R X →ₐ[R] toralAlgebra R X' :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R _).comp (f.baseChange R))

@[simp] theorem toralMap_linear (f : X →ₗ[ℤ] X') (x : X) :
    toralMap R f (toralLinear R x) = toralLinear R (f x) := by
  simp [toralMap, toralLinear]

/-- The forms associated to integral characters generate the entire coordinate algebra. -/
theorem toralAlgHom_ext {A : Type z} [CommRing A] [Algebra R A]
    {f g : toralAlgebra R X →ₐ[R] A}
    (h : ∀ x, f (toralLinear R x) = g (toralLinear R x)) : f = g := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r x =>
    rw [show r ⊗ₜ[ℤ] x = r • ((1 : R) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul]
    exact congrArg (r • ·) (h x)

variable {ι : Type w} {Y : Type z} [AddCommGroup Y] (P : RootDatum ι X Y)

/-- The Weyl action on functions, taking a character to its Weyl translate. -/
def toralAction : P.weylGroup →* (toralAlgebra R X →ₐ[R] toralAlgebra R X) where
  toFun w := toralMap R w.val.weightEquiv.toLinearMap
  map_one' := by
    apply toralAlgHom_ext
    intro x
    rw [toralMap_linear]
    rfl
  map_mul' a b := by
    apply toralAlgHom_ext
    intro x
    change toralMap R _ (toralLinear R x) = toralMap R a.val.weightEquiv.toLinearMap
      (toralMap R b.val.weightEquiv.toLinearMap (toralLinear R x))
    rw [toralMap_linear, toralMap_linear, toralMap_linear]
    rfl

@[simp] theorem toralAction_linear (w : P.weylGroup) (x : X) :
    toralAction R P w (toralLinear R x) = toralLinear R (w • x) :=
  toralMap_linear R w.val.weightEquiv.toLinearMap x

/-- The invariant ring of polynomial functions, with equality tested in the algebra. -/
def toralInvariants : Subalgebra R (toralAlgebra R X) where
  carrier := {p | ∀ w, toralAction R P w p = p}
  algebraMap_mem' r w := (toralAction R P w).commutes r
  mul_mem' ha hb w := by rw [map_mul, ha w, hb w]
  add_mem' ha hb w := by rw [map_add, ha w, hb w]

/-- Product of all root differentials, including both signs in each opposite pair. -/
def rootDiscriminant [Finite ι] : toralInvariants R P := by
  letI := Fintype.ofFinite ι
  refine ⟨∏ i, toralLinear R (P.root i), fun w => ?_⟩
  simp only [map_prod, toralAction_linear, P.weylGroup_apply_root]
  exact Equiv.prod_comp (P.weylGroupToPerm w) (fun i => toralLinear R (P.root i))

theorem rootDiscriminant_val [Fintype ι] :
    (rootDiscriminant R P).val = ∏ i, toralLinear R (P.root i) := by
  unfold rootDiscriminant
  dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

end Algebra

section Schemes

variable (X : Type u) [AddCommGroup X]

/-- The split toral vector space over the base. -/
def toralSpace : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (toralAlgebra R X)))

variable {X} {ι : Type w} {Y : Type z} [AddCommGroup Y] (P : RootDatum ι X Y)

/-- The split space of characteristic polynomials `c`. -/
def toralBase : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (toralInvariants R P)))

/-- The quotient map `π` given by inclusion of the invariants. -/
def toralCover : toralSpace R X ⟶ toralBase R P :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (toralInvariants R P).val).op

/-- The principal open in `c` where the discriminant is invertible. -/
def toralRegular [Finite ι] : (toralBase R P).left.Opens :=
  PrimeSpectrum.basicOpen (rootDiscriminant R P)

end Schemes

/-- Finiteness of the split quotient, in algebraic and scheme form. -/
def ToralCoverFiniteStatement : Prop :=
  ∀ (R X : Type u) [CommRing R] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ι : Type w) (Y : Type z) [AddCommGroup Y] (P : RootDatum ι X Y) [Finite P.weylGroup],
    Module.Finite (toralInvariants R P) (toralAlgebra R X) ∧ IsFinite (toralCover R P).left

end Langlands.Ngo
