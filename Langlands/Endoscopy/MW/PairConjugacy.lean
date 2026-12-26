import Langlands.Endoscopy.MW.Parabolic
import Langlands.GroupScheme.RelativeLevi.ConjugacyReduction

/-! # Rational conjugacy of parabolic pairs -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.MW

/-- Geometric conjugacy of the two rational parabolics suffices for simultaneous
rational conjugacy of the parabolics and their chosen rational Levi factors. -/
def PairConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (P Q : ParabolicPair G),
    (∃ g : Over.mk (toAlgebraicClosure F) ⟶ G.X, RelativeLevi.IsRangeConjugator P.i Q.i g) →
    ∃ p : rationalPoints G, RelativeLevi.IsRangeConjugator P.i Q.i p ∧
      RelativeLevi.IsRangeConjugator P.m Q.m p

end Langlands.Endoscopy.MW
