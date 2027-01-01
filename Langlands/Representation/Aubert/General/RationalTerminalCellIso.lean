import Langlands.Representation.Aubert.General.RationalTerminalCell
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # Invertibility of the open-cell map in terminal degree -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

/-- At the rank given by the number of retained roots, the open-cell map on
the literal Levi is an isomorphism, for every lift and standard cocharacter. -/
def RationalTerminalCellIsoStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (K : Finset (SimpleRoot i ν)) (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
    (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)
    (d : ℕ) (hd : Fintype.card (SimpleRoot i ν) - K.card = d)
    (X : aubertReps.{u,v} hG) (_ : rationalFiniteRank.{u,v} hG i ν hi hν K.card X),
    IsIso ((rationalTerminalCell.{u,v} hG i ν hi hν K n hn ζ hζ d hd).app X)

end Langlands.Aubert.General.RationalPointFamily
