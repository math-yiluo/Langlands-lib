import Langlands.Stabilization.Global.FiniteSlices
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange

/-! # Formation of product tests at a distinguished infinite place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global
open HeckeData

/-- The infinite compact subgroup is closed under replacing the `w` coordinate. -/
def HeckeData.CompactAt {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (w : InfinitePlace F) : Prop :=
  ∀ k l : D.K, infinite F G (splice (.inl w) (ofInfinite F G k.val) (ofInfinite F G l.val)) ∈ D.K

/-- For a product at an infinite place, the open finite level of the
complementary test suffices. The infinite bound may grow. -/
def InfiniteSlicesStatement : Prop :=
  PlaceTestsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G) (w : InfinitePlace F),
    (Langlands.CompactIwasawa.IsMaximalCompact D.K → D.CompactAt w) ∧
    (D.Separated (.inl w) → D.CompactAt w → D.Splits σ (.inl w) ∧
      ∀ b c : D.Bound, ∃ d : D.Bound, d.level = c.level ∧
        ∀ f g : D.symmetric σ, D.HasBound b f.val → D.HasBound c g.val →
          ∀ x y, sliceProduct (.inl w) f.val g.val x y ∈ D.symmetric σ ∧
            D.HasBound d (sliceProduct (.inl w) f.val g.val x y))

end Langlands.Stabilization.Global
