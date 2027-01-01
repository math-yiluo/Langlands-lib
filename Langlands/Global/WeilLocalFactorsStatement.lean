import Langlands.Global.AdelicWeilPositiveQuotient
import Langlands.Global.AdelicLocalInclusion
import Langlands.GroupScheme.Rational.NumberFieldWeilCocycleTransfer

/-! # Individual local factors in adelic Weil restriction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Global.AdelicWeilRestriction
open Langlands.GroupScheme AdelicGroupPoints

universe u

variable (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {W : GroupScheme (Spec (CommRingCat.of F))} [IsAffine W.X.left]
  (w : W ≅ AffineWeil.groupScheme F L G) (p : Place F) (q : Place L)

/-- Insert just the `q`-factor and take its `p`-component downstairs. -/
def localInclusion : PlaceGroupPoints L G q →* PlaceGroupPoints F W p :=
  (atPlace F W p).toMonoidHom.comp
    ((ambientEquiv F L w).symm.toMonoidHom.comp (ofPlace L G q))

/-- Read off the `q`-component of a local point at `p`. -/
def localProjection : PlaceGroupPoints F W p →* PlaceGroupPoints L G q :=
  (atPlace L G q).toMonoidHom.comp
    ((ambientEquiv F L w).toMonoidHom.comp (ofPlace F W p))

/-- Localization, insertion and separation of a single factor. -/
def WeilLocalFactorsStatement : Prop :=
  ∀ (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {W : GroupScheme (Spec (CommRingCat.of F))} [IsAffine W.X.left]
    (w : W ≅ AffineWeil.groupScheme F L G) (p : Place F) (q : Place L),
    Langlands.Global.restrictPlace F L q = p →
    (∀ x, localProjection F L w p q (atPlace F W p x) =
      atPlace L G q (ambientEquiv F L w x)) ∧
    (∀ g, ambientEquiv F L w (ofPlace F W p (localInclusion F L w p q g)) =
      ofPlace L G q g) ∧
    ∀ k g, Commute ((localInclusion F L w p q (localProjection F L w p q k))⁻¹ * k)
      (localInclusion F L w p q g)

end Langlands.Global.AdelicWeilRestriction
