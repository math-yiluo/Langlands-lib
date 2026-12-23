import Langlands.AlgebraicGeometry.CondensedQbarSpecialization
import WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Scalars

/-! # Lifting closed stalk classes on a strictly henselian base -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived

local instance (priority := 100001) (Y : Scheme.{u}) :
    ((ProEt.topology Y).W (A := Ab.{u + 1})).IsMonoidal :=
  GrothendieckTopology.W.monoidal (J := ProEt.topology Y) (A := Ab.{u + 1})

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The unique lift of the geometric point to the final neighbourhood. -/
def terminalLift (x : X) : (residueProEtalePoint X x).fiber.obj (ProEt.mk (𝟙 X)) :=
  ⟨Over.homMk (geometricPoint X x) (Category.comp_id _)⟩

/-- Evaluation of the degree `n` class of a map from the regular module
placed in degree `n`, first at the unit and then at a geometric point. -/
def sectionValue (x : X) (n : ℤ) (K : DerivedCategory (Modules ℓ X))
    (f : (DerivedCategory.singleFunctor (Modules ℓ X) n).obj (Mod.regular (coeff ℓ X)) ⟶ K) :
    (fiber ℓ X x).obj ((DerivedCategory.homologyFunctor _ n).obj K) :=
  let M := (DerivedCategory.homologyFunctor (Modules ℓ X) n).obj K
  let m := DerivedCategory.homSingleToHomology (Mod.regular (coeff ℓ X)) n K f
  let z := Sheaf.unitHomEvalAddEquiv (ProEt.isTerminalMkId X) M.X (Mod.regularHomAddEquiv M m)
  condensedQbarGerm ℓ X x M (ProEt.mk (𝟙 X)) (terminalLift X x) z

/-- Global sections are evaluated at the closed geometric point. Every
ordinary stalk class there has a unique derived lift, whose values at
other points are related by transport of germs. -/
def StrictLocalSectionsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R],
    let X := Spec (.of R)
    let t := closedPoint R
    Projective (Mod.regular (coeff ℓ X)) ∧
    (∀ M : Modules ℓ X, IsIso (condensedQbarGerm ℓ X t M (ProEt.mk (𝟙 X)) (terminalLift X t))) ∧
    ∀ (n : ℤ) (K : DerivedCategory (Modules ℓ X)),
      Function.Bijective (sectionValue ℓ X t n K) ∧
      ∀ (s : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
        (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
        ∀ a, α.app ((DerivedCategory.homologyFunctor _ n).obj K) (sectionValue ℓ X t n K a) =
          sectionValue ℓ X s n K a

end Langlands.Ngo.Support
