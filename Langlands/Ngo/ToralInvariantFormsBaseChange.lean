import Langlands.Ngo.ToralInvariantForms
import Langlands.Ngo.ToralFormDiscriminant

/-! # Specialization of invariant forms and evaluation at a lift -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u v w z t s

namespace Langlands.Ngo

section
variable (k : Type u) [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
  {B : Type t} [CommRing B] [Algebra k B] (a : toralInvariants k P →ₐ[k] B)

/-- Coefficient algebra of the pullback along `a`. -/
abbrev toralAlgebraAt :=
  letI := a.toRingHom.toAlgebra
  B ⊗[toralInvariants k P] toralAlgebra k X

/-- The action fixes the new coefficients and acts simultaneously on functions and characters. -/
def toralFormActionAt : Representation B P.weylGroup (toralForms k X (toralAlgebraAt k P a)) := by
  letI := a.toRingHom.toAlgebra
  exact {
    toFun := fun g => map ((toralCoefficientAction k P g).baseChange B) (toralWeightAction k P g)
    map_one' := by rw [map_one, map_one, LinearMap.baseChange_one]; exact map_id
    map_mul' := fun g h => by
      rw [map_mul, map_mul, LinearMap.baseChange_mul]
      exact TensorProduct.AlgebraTensorModule.map_mul _ _ _ _ }

@[simp] theorem toralFormActionAt_tmul (g : P.weylGroup) (r : B) (f : toralAlgebra k X)
    (v : k ⊗[ℤ] X) :
    letI := a.toRingHom.toAlgebra
    toralFormActionAt k P a g ((r ⊗ₜ[toralInvariants k P] f) ⊗ₜ[k] v) =
      (r ⊗ₜ[toralInvariants k P] toralAction k P g f) ⊗ₜ[k] toralWeightAction k P g v :=
  rfl

/-- Invariants taken inside the module of forms after scalar extension. -/
abbrev toralInvariantFormsAt :=
  letI := a.toRingHom.toAlgebra
  Representation.invariants (k := B) (G := P.weylGroup)
    (V := toralForms k X (toralAlgebraAt k P a)) (toralFormActionAt k P a)

/-- Extend coefficients of a form via `f ↦ 1 ⊗ f`. -/
def toralSpecializeForm (ω : toralForms k X (toralAlgebra k X)) :
    toralForms k X (toralAlgebraAt k P a) := by
  letI := a.toRingHom.toAlgebra
  letI : IsScalarTower k (toralInvariants k P) B :=
    IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  exact (assoc k (toralInvariants k P) B B (toralAlgebra k X) (k ⊗[ℤ] X)).symm
    (1 ⊗ₜ[toralInvariants k P] ω)

@[simp] theorem toralSpecializeForm_tmul (f : toralAlgebra k X) (v : k ⊗[ℤ] X) :
    letI := a.toRingHom.toAlgebra
    toralSpecializeForm k P a (f ⊗ₜ[k] v) = ((1 : B) ⊗ₜ[toralInvariants k P] f) ⊗ₜ[k] v :=
  rfl

variable {k P}

/-- Evaluate the coefficient algebra at a lift of `a` to a `B`-algebra. -/
def toralLiftEval {D : Type s} [CommRing D] [Algebra k D] [Algebra B D] [IsScalarTower k B D]
    (x : toralAlgebra k X →ₐ[k] D)
    (hx : ∀ c : toralInvariants k P, x c.val = algebraMap B D (a c)) :
    toralAlgebraAt k P a →ₐ[B] D := by
  letI := a.toRingHom.toAlgebra
  letI := Algebra.compHom D a.toRingHom
  letI : IsScalarTower (toralInvariants k P) B D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : toralAlgebra k X →ₐ[toralInvariants k P] D := { x.toRingHom with commutes' := hx }
  exact Algebra.TensorProduct.lift (Algebra.ofId B D) g (fun _ _ => Commute.all _ _)

@[simp] theorem toralLiftEval_tmul {D : Type s} [CommRing D] [Algebra k D] [Algebra B D]
    [IsScalarTower k B D] (x : toralAlgebra k X →ₐ[k] D)
    (hx : ∀ c : toralInvariants k P, x c.val = algebraMap B D (a c))
    (r : B) (f : toralAlgebra k X) :
    letI := a.toRingHom.toAlgebra
    toralLiftEval a x hx (r ⊗ₜ[toralInvariants k P] f) = algebraMap B D r * x f :=
  rfl

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The basic one-forms with coefficients specialized along `a`. -/
def ToralGenerators.differentialAt (F : ToralGenerators k P) (i : Fin (Module.finrank ℤ X)) :=
  toralSpecializeForm k P a (F.differential i)

end

/-- A generating system exists. For any such system, its differentials specialize to a basis
of the invariant module, with entries and determinant evaluated by the coordinate lift. -/
def ToralInvariantFormsBaseChangeStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → Nonempty (ToralGenerators k P) ∧
      ∀ (F : ToralGenerators k P) (B : Type t) [CommRing B] [Algebra k B]
        (a : toralInvariants k P →ₐ[k] B),
      letI := a.toRingHom.toAlgebra
      (∃ d : Module.Basis (Fin (Module.finrank ℤ X)) B (toralInvariantFormsAt k P a),
        ∀ i, (d i).val = F.differentialAt a i) ∧
      ∀ (L : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X),
        let M := toralFormRows k L (F.differentialAt a)
        (∀ i j, M i j = (Algebra.TensorProduct.includeRight
          (R := toralInvariants k P) (A := B) ((toralCoordinates k L).symm
            (MvPolynomial.pderiv j (F.polynomial L i))))) ∧
        ∀ (D : Type s) [CommRing D] [Algebra k D] [Algebra B D] [IsScalarTower k B D]
          (x : toralAlgebra k X →ₐ[k] D)
          (hx : ∀ c : toralInvariants k P, x c.val = algebraMap B D (a c)),
          let y := x.comp (toralCoordinates k L).symm.toAlgHom
          (∀ i j, toralLiftEval a x hx (M i j) = y (MvPolynomial.pderiv j (F.polynomial L i))) ∧
          (M.map (toralLiftEval a x hx)).det = y (F.jacobian L)

end Langlands.Ngo
