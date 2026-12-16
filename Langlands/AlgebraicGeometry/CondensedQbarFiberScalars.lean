import Langlands.Geometry.Perverse.Basic
import WeilConjectures.CategoryTheory.ModuleObjects.SMulNatTrans

/-! # Scalar action on geometric fibres of condensed modules -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

/-- Multiplication on an internal module by the value at one of the
regular-module endomorphism associated to a coefficient function. -/
def coefficientFunctionAction (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    (a : PadicAlgCl.finiteIntermediateFieldValued ℓ X) :
    𝟭 (Modules ℓ X) ⟶ 𝟭 (Modules ℓ X) :=
  Mod.smulNatTrans (η[coeff ℓ X] ≫ (condensedQbarScalar ℓ X a).asHom.hom)

/-- The action on each geometric fibre is the value of the function there.
Consequently every natural transformation of the underlying abelian-group
fibre functors on internal modules lifts uniquely to a linear one. -/
def CondensedQbarFiberScalarsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X],
    (∀ (a : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (x : X) (M : Modules ℓ X),
      (fiber ℓ X x).map ((coefficientFunctionAction ℓ X a).app M) =
        a.1 x • 𝟙 ((fiber ℓ X x).obj M)) ∧
    (let F := forget₂ (ModuleCat.{u + 1} (PadicAlgCl ℓ)) Ab.{u + 1}
     ∀ (x y : X) (α : fiber ℓ X x ⋙ F ⟶ fiber ℓ X y ⋙ F),
       ∃! β : fiber ℓ X x ⟶ fiber ℓ X y, Functor.whiskerRight β F = α)

end Langlands.AlgebraicGeometry
