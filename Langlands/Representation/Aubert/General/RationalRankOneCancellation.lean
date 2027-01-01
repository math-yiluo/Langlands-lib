import Langlands.Representation.Aubert.General.RationalTerminalExpansion
import Langlands.Representation.Aubert.General.RationalCellWeights

/-! # Boundary cancellation for maximal standard Levi subgroups -/

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing CutComplex
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
set_option maxHeartbeats 1600000

/-- The incoming arrow at degree one is killed by every expansion with
balanced weights, on all objects of the penultimate support rank. -/
def RationalRankOneCancellationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (t : ℕ) (_ : t + 1 = Fintype.card (SimpleRoot i ν))
    (h : Finset (SimpleRoot i ν) → ℂ) (_ : HasBalancedCellWeights hG i ν hi hν h)
    (X : aubertReps.{u,v} hG) (_ : rationalFiniteRank.{u,v} hG i ν hi hν t X),
    let A := rationalCellDiagram.{u,v} hG i ν hi hν
    let Y := (A.quotient 1).obj X
    ∀ (f : (A.degree 1).obj Y ⟶ X), IsTerminalExpansion.{u,v} hG i ν hi hν 1 h X f →
      (A.diff 0).app Y ≫ f = 0

end Langlands.Aubert.General.RationalPointFamily
