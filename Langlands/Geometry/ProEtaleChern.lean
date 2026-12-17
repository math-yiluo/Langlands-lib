import Langlands.Geometry.KummerTate
import Langlands.Geometry.ProEtaleKummer
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Finite.FiniteIntegralCategoryWitnesses
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Integral.TowerIntegralPullbackData

/-! # The class of a line bundle in the inverse limit of roots of unity -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.SpTowerClasses

universe u

namespace Langlands.Geometry

open KummerTate ProEtaleKummer

attribute [local instance 100001] finiteIntegralAbDerived

namespace ProEtaleChern

/-- The constant integer sheaf used for the line bundle class. -/
abbrev integers (X : Scheme.{u}) :=
  (SpTowerClasses.integers X).obj (Opposite.op 0)

/-- Canonical comparison on the source of the class. -/
def pullInt {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (upperStar AddCommGrpCat.{u+1} g).obj (integers Y) ⟶ integers X :=
  (integerPull g).app (Opposite.op 0)

/-- Apply the boundary of the sequence of compatible roots to the Picard class. -/
def chern (X : Scheme.{u}) (ℓ : ℕ) (h : (sequence X ℓ).ShortExact) (L : X.Pic) :
    (DerivedCategory.singleFunctor (DiagonalAb X) 0).obj (integers X) ⟶
      ((DerivedCategory.singleFunctor (DiagonalAb X) 0).obj (roots X ℓ))⟦(2 : ℤ)⟧ :=
  kummerComposite (sequence X ℓ) h (lineBundleEtaleClass X L)

end ProEtaleChern

open ProEtaleChern

/-- Additivity and pullback of the degree-two Kummer class before scalar extension. -/
def ProEtaleChernStatement : Prop :=
  ∀ (ℓ : ℕ),
    (∀ (X : Scheme.{u}) (h : (sequence X ℓ).ShortExact) (L M : X.Pic),
      chern X ℓ h (L * M) = chern X ℓ h L + chern X ℓ h M) ∧
    ∀ (X Y : Scheme.{u}) (g : X ⟶ Y) (hX : (sequence X ℓ).ShortExact)
      (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic)
      (a : (upperStar AddCommGrpCat.{u+1} g).obj (roots Y ℓ) ⟶ roots X ℓ),
      (∀ n, a ≫ pr X ℓ n = (upperStar AddCommGrpCat.{u+1} g).map (pr Y ℓ n) ≫
        upperStarRootsOfUnitySheafHom g (ℓ ^ n)) →
      mapSingleArrow (upperStar AddCommGrpCat.{u+1} g) 2 (chern Y ℓ hY L) ≫
          ((DerivedCategory.singleFunctor (DiagonalAb X) 0).map a)⟦(2 : ℤ)⟧' =
        (DerivedCategory.singleFunctor (DiagonalAb X) 0).map (pullInt g) ≫
          chern X ℓ hX (Scheme.Pic.map g L)

end Langlands.Geometry
