import Langlands.Stabilization.Global.RestrictedHecke

/-! # Assembling arbitrary local factors in the symmetric Hecke module -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

local notation "A" => AdelicGroupPoints F G

/-- The joint infinite component of `x` and finite component of `y`. -/
def mix (x y : A) : A := pair F G (infinite F G x) (finite F G y)

/-- Separation for the two adelic factors, with the infinite places together. -/
structure SeparatedInfinity (D : HeckeData F G) : Prop where
  centre : ∀ z w : D.X, mix z.val w.val ∈ D.X
  twist : ∀ x y, D.θ (mix x y) = mix (D.θ x) (D.θ y)

end HeckeData

/-- Closure under formation of restricted products, for all sufficiently
large finite sets simultaneously for all choices of the factors. -/
def HeckeAssemblyStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement → RestrictedHeckeStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    D.CompatibleLevels L → HeckeData.Covers L → D.SeparatedInfinity →
    (∀ p : FinitePlace F, D.Separated (.inr p)) →
    (∃ f : D.symmetric σ, f.val 1 ≠ 0) →
    ∃ V : Finset (FinitePlace F), ∀ S : Finset (FinitePlace F), V ⊆ S →
      ∀ u v, D.restricted σ L S u v ∈ D.symmetric σ

end Langlands.Stabilization.Global
