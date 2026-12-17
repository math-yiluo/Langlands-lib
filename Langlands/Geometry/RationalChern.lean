import Langlands.Geometry.ProEtaleChern
import Langlands.Geometry.Perverse.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ForgetRightDerivedLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicAlgClFlat
import WeilConjectures.TateTwist.Pullback

/-! # The rational Kummer class with its Tate twist -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.SpTowerClasses
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

open Perverse KummerTate ProEtaleKummer

attribute [local instance 100001] finiteIntegralAbDerived

namespace RationalChern

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- Use the small derived category of the condensed module objects. -/
@[instance_reducible] def derived : HasDerivedCategory.{u+1} (Modules ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u+1, u+1, u+2} _

attribute [local instance 100001] derived

/-- Free modules over the condensed algebraic closure on the pro-étale site. -/
abbrev free : DiagonalAb X ⥤ Modules ℓ X := Mod.free (coeff ℓ X)

/-- A free module on the constant integer sheaf, keeping its distinguished generator. -/
abbrev source := (free ℓ X).obj (ProEtaleChern.integers X)

/-- Comparison from the free module on compatible roots to the twist in degree one. -/
def toTwist : (free ℓ X).obj (roots X ℓ) ⟶ tateTwist X ℓ 1 :=
  rational X ℓ ≫ (λ_ (tateTwistOne X ℓ)).inv

/-- The Kummer boundary with coefficients extended to the condensed algebraic closure. -/
def chern (h : (sequence X ℓ).ShortExact) (L : X.Pic) :
    (DerivedCategory.singleFunctor (Modules ℓ X) 0).obj (source ℓ X) ⟶
      (tateTwistDerived X ℓ 1)⟦(2 : ℤ)⟧ :=
  mapSingleArrow (free ℓ X) 2 (ProEtaleChern.chern X ℓ h L) ≫
    ((DerivedCategory.singleFunctor (Modules ℓ X) 0).map (toTwist ℓ X))⟦(2 : ℤ)⟧'

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

abbrev pull := CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g

/-- Pull back free modules and then apply the comparison on the integer sheaf. -/
def pullSource : (pull ℓ g).obj (source ℓ Y) ⟶ source ℓ X :=
  (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) g).hom.app
    (ProEtaleChern.integers Y) ≫ (free ℓ X).map (ProEtaleChern.pullInt g)

end RationalChern

open RationalChern

attribute [local instance 100001] RationalChern.derived

/-- The rational Kummer class is additive and compatible with geometric pullback. -/
def RationalChernStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (X : Scheme.{u}) (h : (sequence X ℓ).ShortExact) (L M : X.Pic),
      chern ℓ X h (L * M) = chern ℓ X h L + chern ℓ X h M) ∧
    ∀ (k : Type u) [Field k] [NeZero (ℓ : k)] (X Y : Scheme.{u}) (g : X ⟶ Y)
      (f : Y ⟶ Spec (.of k)) (hX : (sequence X ℓ).ShortExact)
      (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic),
      mapSingleArrow (pull ℓ g) 2 (chern ℓ Y hY L) ≫
          ((DerivedCategory.singleFunctor (Modules ℓ X) 0).map
            (upperStarTateTwistIso ℓ g f 1).hom)⟦(2 : ℤ)⟧' =
        (DerivedCategory.singleFunctor (Modules ℓ X) 0).map (pullSource ℓ g) ≫
          chern ℓ X hX (Scheme.Pic.map g L)

end Langlands.Geometry
