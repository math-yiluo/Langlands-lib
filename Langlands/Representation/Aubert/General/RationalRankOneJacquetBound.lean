import Langlands.Representation.Aubert.Twisted.RankFaceIso
import Langlands.Representation.Aubert.General.RationalOppositeInduction

/-! # Total Jacquet length for induction of finite-length cuspidal objects -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- Across all maximal standard targets the Jacquet length of a maximal
induction is at most twice the source length on the full-rank Levi stratum. -/
def RationalRankOneJacquetBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)]
    (K : Finset (SimpleRoot i ν)) (_ : K.card + 1 = Fintype.card (SimpleRoot i ν)),
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    let hL := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
    haveI := hL.isAffineHom
    letI : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
      pointTopology
    ∀ (Y : aubertReps.{u,v} hL),
      rationalFiniteRank.{u,v} hL (leviAubertTorus hG i ν K) ν
        (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) K.card Y →
      let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj
        (pullback (leviRationalPointHomeomorph i ν K).symm Y)
      (∑ J : {J : Finset (SimpleRoot i ν) // J.card = K.card},
        repLength ((jacquetFunctor.{u,max (u+1) v}
          (isSemidirectDecomposition_of_standardCocharacterStatement
            i ν standardCocharacter hG hi hν J.val)
          (canonicalStandardUnipotent_isClosed hG i ν hi hν J.val)).obj X).representation) ≤
        2 * repLength Y.representation

end Langlands.Aubert.General.RationalPointFamily
