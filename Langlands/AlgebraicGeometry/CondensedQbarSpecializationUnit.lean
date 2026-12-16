import Langlands.AlgebraicGeometry.CondensedQbarSpecialization

/-! # Normalization of specialization on the coefficient module -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonObj Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

/-- The unit of the ring of sections of the coefficient monoid. -/
def condensedQbarOne (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (U : X.ProEt) :
    (coeff ℓ X).obj.obj (op U) :=
  (η[(sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).obj (coeff ℓ X)]).app (op U)
    (ULift.up (1 : ℤ))

/-- The germ of one has coordinate one, and every linear transport of germs
acts by the identity on the regular module in these coordinates. -/
def CondensedQbarSpecializationUnitStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}),
    (∀ (x : X) (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
      fiberRegularCoordinates ℓ X x
        (condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a (condensedQbarOne ℓ X U)) = 1) ∧
    (∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      ∀ z : (fiber ℓ X t).obj (Mod.regular (coeff ℓ X)),
        fiberRegularCoordinates ℓ X s (α.app (Mod.regular (coeff ℓ X)) z) =
          fiberRegularCoordinates ℓ X t z)

end Langlands.AlgebraicGeometry
