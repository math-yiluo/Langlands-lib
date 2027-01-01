import Langlands.Representation.Aubert.General.RationalDeligneLusztig
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient
import Langlands.Representation.Homological.RegularExt
import Langlands.GroupScheme.Rational.RelativeRank
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Degreewise Bernstein–Bezrukavnikov–Kazhdan comparison on finite length -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

/-- On finite length, smooth Ext into the regular bimodule vanishes below the
central rank. In degree `z + q` it is naturally isomorphic to degree `q` of
the Deligne–Lusztig complex of the smooth contragredient. -/
def RationalBBKStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)],
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : TotallyDisconnectedSpace (RationalPoint k G.X) :=
      rationalPoint_totallyDisconnectedSpace_of_localField k G.X
    let Q := SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
    let z := GroupScheme.rationalCharacterRank G
    (∀ n : ℕ, n < z → ∀ X : Q.FullSubcategory,
      IsZero ((SmoothRep.regularExt.{u, max (u + 1) v} (RationalPoint k G.X) n).obj (op X.obj))) ∧
    ∀ q : ℕ, Nonempty
      (Q.ι.op ⋙ SmoothRep.regularExt.{u, max (u + 1) v} (RationalPoint k G.X) (z + q) ≅
        Q.ι.op ⋙ SmoothRep.contragredientFunctor ⋙ rationalDLCohomology.{u, v} hG i ν hi hν q)

end Langlands.Aubert.General.RationalPointFamily
