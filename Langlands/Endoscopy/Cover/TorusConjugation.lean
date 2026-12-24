import Langlands.Endoscopy.Cover.BorelPresentation
import Langlands.GroupScheme.AutomorphicAction

/-! # The lifting of torus conjugation to the simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Evaluate an algebraic action of the maximal torus on the simply connected
cover on the base field. -/
def torusConjugationPoints (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (a : Choice k G) (A : AutomorphicAction a.torus.toGrp a.cover) :
    TorusPoints k a.torus →* MulAut (ReductivePoints k a.cover) :=
  A.pointsAction ((algSpec (CommRingCat.of k)).obj (.op (CommAlgCat.of k k)))

/-- Every maximal torus has an algebraic action realizing the continuous
conjugation laws of the rational-point presentation. -/
def TorusConjugationStatement : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (a : Choice k G),
    ∃ A : AutomorphicAction a.torus.toGrp a.cover,
      IsTorusConjugation k G a (torusConjugationPoints k G a A)

end Langlands.Endoscopy.Cover
