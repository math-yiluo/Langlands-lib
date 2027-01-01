import Langlands.Global.AdelicWeilPositiveQuotient
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Canonical automorphic Hilbert spaces under Weil restriction -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Global.AdelicWeilRestriction
open RestrictionSplitCentre

/-- The canonical right actions agree through the adelic isomorphism of
Weil restriction, allowing for the normalization of the quotient measures. -/
def CanonicalWeilIsometryStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {W : GroupScheme (Spec (CommRingCat.of F))} [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hW : IsConnectedReductive W) (hG : IsConnectedReductive G)
    (w : W ≅ AffineWeil.groupScheme F K G),
    ∃ T : Lp ℂ 2 (canonicalMeasure F W) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure K G),
      ∀ g y, T (canonicalL2RightAction F W centralSplitTorusCharacter hW g y) =
        canonicalL2RightAction K G centralSplitTorusCharacter hG (ambientEquiv F K w g) (T y)

end Langlands.Global.AdelicWeilRestriction
