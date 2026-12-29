import Langlands.Stabilization.Global.HeckeNonzero
import Langlands.Stabilization.Global.PlaceTests

/-! # Nonvanishing on the slices at one place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Global

universe z

/-- Global nonvanishing implies nonvanishing for the local action of the
span of the slices of the symmetric test space, at any place. -/
def HeckeLocalNonzeroStatement : Prop :=
  HeckeNonzeroStatement.{z} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (_ : D.ProductAt σ S) (v : Place F) {M : HaarData (PlaceGroupPoints F G v)}
    (R : TestAction.{z} M (D.localTests σ v)),
    D.X = ⊥ → D.SeparatesIdentity σ → Nontrivial R.V → ∃ p, R.act p ≠ 0

end Langlands.Stabilization.Global
