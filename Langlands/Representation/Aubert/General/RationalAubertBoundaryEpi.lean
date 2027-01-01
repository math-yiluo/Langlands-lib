import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # A natural epimorphism killing the incoming terminal differential -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Langlands.AlgebraicGeometry.PointTopology

set_option maxHeartbeats 1600000

/-- Restrict the complex to rank `t` and evaluate it on the first terminal quotient.
In the final degree there is an objectwise epimorphism to the original object
which kills the entire incoming differential, naturally in that object. -/
def RationalAubertBoundaryEpiStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [LinearOrder (SimpleRoot i ν)] [Fintype (SimpleRoot i ν)]
    (t : ℕ) (_ : t < Fintype.card (SimpleRoot i ν)),
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.smooth
    haveI : T2Space k := BruhatTits.localField_t2Space k
    haveI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    haveI : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
    let C := rationalFaceFamily hG i ν hi hν
    haveI : ∀ s, CompactSpace (Induction.LeftQuotient (C.P s)) := rationalFaceFamily_compact hG i ν hi hν
    let j := (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
    let F := rationalAubertRankFunctor.{u,v} hG i ν hi hν t
    let A := (Complex.signedQuotients.{u,u,max (u+1) v}
      C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono).pre (j ⋙ F)
    let d := Fintype.card (SimpleRoot i ν) - t
    ∃ f : A.degree d ⟶ j, A.incoming d ≫ f = 0 ∧ ∀ X, Epi (f.app X)

end Langlands.Aubert.General.RationalPointFamily
