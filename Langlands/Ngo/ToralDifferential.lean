import Langlands.Ngo.ToralGenerators
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RepresentationTheory.Invariants

/-! # Polynomial one-forms on the split toral Lie algebra -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u v w z t

namespace Langlands.Ngo

variable (k : Type u) [Field k] (X : Type w) [AddCommGroup X]

/-- One-forms with coefficients in `A`, with the coefficient factor first. -/
abbrev toralForms (A : Type t) [CommRing A] [Algebra k A] := A ⊗[k] (k ⊗[ℤ] X)

section Comparison
variable (A : Type t) [CommRing A] [Algebra k A]

/-- Put the character differential first instead of the coefficient. -/
abbrev toralFormsComm : toralForms k X A ≃ₗ[k] (k ⊗[ℤ] X) ⊗[k] A :=
  TensorProduct.comm k A _

/-- A diagonal action in the other tensor order is obtained by swapping the maps. -/
theorem toralFormsComm_map {R : Type*} [CommRing R] [Algebra k R] [Algebra R A]
    [IsScalarTower k R A] (f : A →ₗ[R] A) (g : Module.End k (k ⊗[ℤ] X))
    (ω : toralForms k X A) :
    toralFormsComm k X A (map f g ω) =
      TensorProduct.map g (f.restrictScalars k) (toralFormsComm k X A ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul c v => rfl
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- Scalar multiplication acts on the coefficient factor in either convention. -/
theorem toralFormsComm_smul {R : Type*} [CommRing R] [Algebra R A]
    (r : R) (c : A) (v : k ⊗[ℤ] X) :
    toralFormsComm k X A (r • (c ⊗ₜ[k] v)) = v ⊗ₜ[k] (r • c) := by
  rw [TensorProduct.smul_tmul', TensorProduct.comm_tmul]

end Comparison

/-- The first-order substitution sending a linear polynomial `v` to `(v, 1 ⊗ v)`. -/
def toralFirstOrder : toralAlgebra k X →ₐ[k]
    TrivSqZeroExt (toralAlgebra k X) (toralForms k X (toralAlgebra k X)) :=
  SymmetricAlgebra.lift
    (((TrivSqZeroExt.inlAlgHom k _ _).toLinearMap.comp (SymmetricAlgebra.ι k _)) +
      ((TrivSqZeroExt.inrHom _ _).restrictScalars k).comp (TensorProduct.mk k _ _ 1))

/-- The polynomial differential is the square-zero component of the first-order substitution. -/
def toralDifferential (f : toralAlgebra k X) : toralForms k X (toralAlgebra k X) :=
  (toralFirstOrder k X f).snd

variable {X} {ι : Type v} {Y : Type z} [AddCommGroup Y] (P : RootDatum ι X Y)

/-- The linear Weyl action on character differentials. -/
def toralWeightAction : Representation k P.weylGroup (k ⊗[ℤ] X) where
  toFun g := g.val.weightEquiv.toLinearMap.baseChange k
  map_one' := LinearMap.baseChange_one ℤ X
  map_mul' g h := LinearMap.baseChange_mul g.val.weightEquiv.toLinearMap h.val.weightEquiv.toLinearMap

/-- The action on polynomial coefficients, linear over the invariant ring. -/
def toralCoefficientAction : Representation (toralInvariants k P) P.weylGroup (toralAlgebra k X) where
  toFun g :=
    { (toralAction k P g).toAddMonoidHom with
      map_smul' := fun c f => by
        change toralAction k P g (c.val * f) = c.val * toralAction k P g f
        rw [map_mul, c.property g] }
  map_one' := LinearMap.ext fun f => AlgHom.congr_fun (map_one (toralAction k P)) f
  map_mul' g h := LinearMap.ext fun f => AlgHom.congr_fun (map_mul (toralAction k P) g h) f

/-- Simultaneous action on coefficients and character differentials. -/
def toralFormAction : Representation (toralInvariants k P) P.weylGroup
    (toralForms k X (toralAlgebra k X)) where
  toFun g := map (toralCoefficientAction k P g) (toralWeightAction k P g)
  map_one' := by rw [map_one, map_one]; exact map_id
  map_mul' g h := by rw [map_mul, map_mul]; exact TensorProduct.AlgebraTensorModule.map_mul _ _ _ _

@[simp] theorem toralFormAction_tmul (g : P.weylGroup) (f : toralAlgebra k X) (v : k ⊗[ℤ] X) :
    toralFormAction k P g (f ⊗ₜ[k] v) = toralAction k P g f ⊗ₜ[k] toralWeightAction k P g v :=
  rfl

/-- The diagonal action is semilinear for multiplication by any polynomial. -/
theorem toralFormAction_smul (g : P.weylGroup) (r : toralAlgebra k X)
    (ω : toralForms k X (toralAlgebra k X)) :
    toralFormAction k P g (r • ω) = toralAction k P g r • toralFormAction k P g ω := by
  induction ω using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul f x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, toralFormAction_tmul, map_mul,
      toralFormAction_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- The invariant module of polynomial one-forms. -/
abbrev toralInvariantForms := (toralFormAction k P).invariants

variable {k P} [Module.Free ℤ X] [Module.Finite ℤ X] (F : ToralGenerators k P)

/-- Differential of a basic invariant. -/
def ToralGenerators.differential (i : Fin (Module.finrank ℤ X)) :=
  toralDifferential k X (F.equiv (MvPolynomial.X i)).val

/-- The differentials are invariant and their coordinates are the gradient rows. -/
def ToralDifferentialStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) (F : ToralGenerators k P) (i : Fin (Module.finrank ℤ X)),
    F.differential i ∈ toralInvariantForms k P ∧
    ∀ (L : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) j,
      toralCoordinates k L (((L.baseChange k).baseChange (toralAlgebra k X)).repr
        (F.differential i) j) = MvPolynomial.pderiv j (F.polynomial L i)

end Langlands.Ngo
