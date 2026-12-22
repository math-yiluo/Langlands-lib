import Langlands.Ngo.Support.SupportFiltration
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Exterior freeness on a product summand and its geometric sectors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum TensorProduct
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The map on total ordinary stalks induced by a derived morphism. -/
def stalkTotalMap (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (x : X) {B C : Db ℓ X} (f : B ⟶ C) :
    stalkTotal ℓ B x →ₗ[PadicAlgCl ℓ] stalkTotal ℓ C x :=
  DirectSum.lmap fun n => ((stalk ℓ X x n).map f).hom

/-- The projector onto a vector-space retract commutes with the degree-one
operators on the ambient space. -/
def CommutesWithGenerators {F : Type*} [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    {H : Type*} [AddCommGroup H] [Module F H] [Module (ExteriorAlgebra F V) H]
    (e : H →ₗ[F] H) : Prop :=
  ∀ (v : V) (a : H), e (ExteriorAlgebra.ι F v • a) = ExteriorAlgebra.ι F v • e a

/-- The exterior action on a direct summand is compatible with both maps.
Freeness refers to this action on the original underlying vector space. -/
def FreeInducedAction {F : Type*} [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    {H M : Type*} [AddCommGroup H] [Module F H] [Module (ExteriorAlgebra F V) H]
    [AddCommGroup M] [Module F M] (s : M →ₗ[F] H) (p : H →ₗ[F] M) : Prop :=
  let A := ExteriorAlgebra F V
  Module.Finite F M ∧ ∃ _ : Module A M, IsScalarTower F A M ∧ Module.Free A M ∧
    (∀ (a : A) (m : M), s (a • m) = a • s m) ∧ (∀ (a : A) (y : H), p (a • y) = a • p y)

/-- Conditional use of a cohomological product comparison. The abelian
factor carries the free action and the other factor is a coefficient space.
Only commutation on generators is required of the two projectors. -/
def StalkProductActionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X) (C : Db ℓ X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module.Finite (PadicAlgCl ℓ) V],
    let F := PadicAlgCl ℓ
    let A := ExteriorAlgebra F V
    let H := stalkTotal ℓ C x
    ∀ (P E : Type (u+1)) [AddCommGroup P] [Module F P] [Module A P] [IsScalarTower F A P]
      [Module.Finite F P] [Module.Free A P] [AddCommGroup E] [Module F E] [Module.Finite F E]
      (s : H →ₗ[F] P ⊗[F] E) (p : P ⊗[F] E →ₗ[F] H),
      Function.LeftInverse p s → CommutesWithGenerators V (s.comp p) →
      Module.Finite F H ∧ ∃ _ : Module A H, IsScalarTower F A H ∧ Module.Free A H ∧
        (∀ (a : A) (m : H), s (a • m) = a • s m) ∧
        (∀ (a : A) (y : P ⊗[F] E), p (a • y) = a • p y) ∧
        ∀ (B : Db ℓ X) (r : Retract B C),
          CommutesWithGenerators V (stalkTotalMap ℓ x (r.r ≫ r.i)) →
          FreeInducedAction V (stalkTotalMap ℓ x r.i) (stalkTotalMap ℓ x r.r)

end Langlands.Ngo.Support
