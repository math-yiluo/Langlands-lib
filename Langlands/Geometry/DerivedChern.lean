import Langlands.Geometry.ChernSource
import WeilConjectures.SmoothPurity.TateTwistBoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AdjunctionShift

/-! # The Kummer class as an arrow from the derived tensor unit -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

open Perverse ProEtaleKummer

attribute [local instance 100001] RationalChern.derived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

namespace DerivedChern

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- Use the generator of the free module to represent the rational class on the unit. -/
def chern (h : (sequence X ℓ).ShortExact) (L : X.Pic) :
    𝟙_ (DerivedCategory (Modules ℓ X)) ⟶ (tateTwistDerived X ℓ 1)⟦(2 : ℤ)⟧ :=
  (CondensedRing.tateTwistDerivedZeroIso ℓ X).inv ≫
    (DerivedCategory.singleFunctor (Modules ℓ X) 0).map (ChernSource.generator ℓ X) ≫
      RationalChern.chern ℓ X h L

end DerivedChern

open DerivedChern

/-- Additivity and pullback using the derived unit and shifted Tate comparisons. -/
def DerivedChernStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (X : Scheme.{u}) (h : (sequence X ℓ).ShortExact) (L M : X.Pic),
      chern ℓ X h (L * M) = chern ℓ X h L + chern ℓ X h M) ∧
    ∀ (k : Type u) [Field k] [NeZero (ℓ : k)] (X Y : Scheme.{u}) (g : X ⟶ Y)
      (f : Y ⟶ Spec (.of k)) (hX : (sequence X ℓ).ShortExact)
      (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic),
      (RationalChern.pull ℓ g).leftDerivedFunctor.map (chern ℓ Y hY L) ≫
          (upperStarShiftTateTwistDerivedIso ℓ g f 1 2).hom =
        (CondensedRing.leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ) g).hom ≫
          chern ℓ X hX (Scheme.Pic.map g L)

end Langlands.Geometry
