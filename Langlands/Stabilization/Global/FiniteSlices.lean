import Langlands.Stabilization.Global.PlaceTests

/-! # Products of slices at a finite place -/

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

/-- The point with component `x` at `v` and components of `y` everywhere else. -/
def splice (v : Place F) (x y : A) : A :=
  ofPlace F G v (atPlace F G v x) * (awayPart v y).val

/-- Compatibility of the central subgroup and twisting automorphism with the place. -/
structure Separated (D : HeckeData F G) (v : Place F) : Prop where
  centre : ∀ z w : D.X, splice v z.val w.val ∈ D.X
  twist : ∀ x y, D.θ (splice v x y) = splice v (D.θ x) (D.θ y)

/-- The product of a local slice of `f` with the complementary slice of `g`. -/
def sliceProduct (v : Place F) (f g : A → ℂ) (x y : A) : A → ℂ :=
  fun t => f (splice v t y) * g (splice v x t)

end HeckeData

open HeckeData

/-- Closure of the symmetric Hecke space at a finite place, uniformly in the
fixed coordinates of the slices. The infinite coefficient space need not increase. -/
def FiniteSlicesStatement : Prop :=
  PlaceTestsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G) (p : FinitePlace F),
    D.Separated (.inr p) → D.Splits σ (.inr p) ∧
    ∀ b c : D.Bound, ∃ d : D.Bound, d.coeff = c.coeff ∧
      ∀ f g : D.symmetric σ, D.HasBound b f.val → D.HasBound c g.val →
        ∀ x y, sliceProduct (.inr p) f.val g.val x y ∈ D.symmetric σ ∧
          D.HasBound d (sliceProduct (.inr p) f.val g.val x y)

end Langlands.Stabilization.Global
