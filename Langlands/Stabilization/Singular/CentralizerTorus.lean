import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerStatement
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Maximal tori in the full centralizer of a point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme
set_option autoImplicit false
universe u

/-- A maximal torus of a connected reductive full centralizer contains the
centralized point and is maximal in the ambient group. Maximality also descends. -/
def CentralizerTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) (x : rationalPoints G)
    (I : GroupScheme (Spec (CommRingCat.of F))) (j : I ⟶ G),
    (G.pointCentralizer x).IsRepresentedBy j → IsClosedSubgroup j → IsConnectedReductive I →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ I),
      IsMaximalTorus i ↔ IsMaximalTorus (i ≫ j) ∧ ∃ t, rationalPoints.map (i ≫ j) t = x

end Langlands.Stabilization.Singular
