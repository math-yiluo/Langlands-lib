import Langlands.Ngo.ToralQuotient
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic

/-! # Extending scalars in the split toral quotient -/

noncomputable section

open scoped TensorProduct

universe u v w z t

namespace Langlands.Ngo

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (X : Type w) [AddCommGroup X]

/-- The coefficient map on toral functions. -/
def toralScalarMap : toralAlgebra R X →+* toralAlgebra S X :=
  letI := Algebra.compHom (toralAlgebra S X) (algebraMap R S)
  (SymmetricAlgebra.lift (LinearMap.liftBaseChange R
    (((SymmetricAlgebra.ι S (S ⊗[ℤ] X)).restrictScalars ℤ).comp
      (TensorProduct.mk ℤ S X 1)))).toRingHom

@[simp] theorem toralScalarMap_linear (x : X) :
    toralScalarMap R S X (toralLinear R x) = toralLinear S x := by
  let _ := Algebra.compHom (toralAlgebra S X) (algebraMap R S)
  simp [toralScalarMap, toralLinear]
  exact one_smul R (toralLinear S x)

theorem toralScalarMap_algebraMap (r : R) :
    toralScalarMap R S X (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
  unfold toralScalarMap
  exact AlgHom.commutes _ r

variable {X} {ι : Type z} {Y : Type t} [AddCommGroup Y] (P : RootDatum ι X Y)

/-- Extension of coefficients commutes with every Weyl transformation. -/
theorem toralScalarMap_action (w : P.weylGroup) (f : toralAlgebra R X) :
    toralScalarMap R S X (toralAction R P w f) = toralAction S P w (toralScalarMap R S X f) := by
  let _ := Algebra.compHom (toralAlgebra S X) (algebraMap R S)
  let m : toralAlgebra R X →ₐ[R] toralAlgebra S X :=
    { toralScalarMap R S X with commutes' := toralScalarMap_algebraMap R S X }
  let a : toralAlgebra S X →ₐ[R] toralAlgebra S X :=
    { (toralAction S P w).toRingHom with
      commutes' := fun r => (toralAction S P w).commutes (algebraMap R S r) }
  have h : m.comp (toralAction R P w) = a.comp m := by
    apply toralAlgHom_ext
    intro x
    change toralScalarMap R S X (toralAction R P w (toralLinear R x)) =
      toralAction S P w (toralScalarMap R S X (toralLinear R x))
    simp
  exact DFunLike.congr_fun h f

/-- Extension of coefficients on the invariant subalgebras. -/
def invariantScalarMap : toralInvariants R P →+* toralInvariants S P :=
  ((toralScalarMap R S X).comp (toralInvariants R P).val.toRingHom).codRestrict
    (toralInvariants S P) fun f w => by
      change toralAction S P w (toralScalarMap R S X f.val) = toralScalarMap R S X f.val
      rw [← toralScalarMap_action, f.property w]

@[simp] theorem invariantScalarMap_discriminant [Finite ι] :
    invariantScalarMap R S P (rootDiscriminant R P) = rootDiscriminant S P := by
  let _ := Fintype.ofFinite ι
  apply Subtype.ext
  change toralScalarMap R S X (rootDiscriminant R P).val = _
  simp [rootDiscriminant_val]

/-- The two coefficient maps exhibit the toral quotient after base change.
Flatness of the extension or invertibility of the group order suffices. -/
def ToralScalarExtensionStatement : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (X : Type w) [AddCommGroup X] (ι : Type z) (Y : Type t) [AddCommGroup Y]
    (P : RootDatum ι X Y) [Finite P.weylGroup],
    (Module.Flat R S ∨ IsUnit (Nat.card P.weylGroup : R)) →
    (∃ e : S ⊗[R] toralAlgebra R X ≃ₐ[S] toralAlgebra S X,
      ∀ f, e (1 ⊗ₜ[R] f) = toralScalarMap R S X f) ∧
    (∃ e : S ⊗[R] (toralInvariants R P) ≃ₐ[S] toralInvariants S P,
      ∀ f, e (1 ⊗ₜ[R] f) = invariantScalarMap R S P f)

end Langlands.Ngo
