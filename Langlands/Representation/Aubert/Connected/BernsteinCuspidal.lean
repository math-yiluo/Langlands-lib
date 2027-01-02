import Langlands.Representation.Aubert.Connected.BernsteinAction
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient

/-! # Regular Ext and the contragredient on cuspidal objects -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- The comparison on all finite-length cuspidal objects, natural for every
morphism in their full subcategory. -/
def RationalBernsteinCuspidalStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (hfin : RationalRegularExtFiniteLength.{u,v} hG),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
    let B := rationalBernsteinAction hG i hi hfin
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.smooth
    haveI : T2Space k := BruhatTits.localField_t2Space k
    haveI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    haveI : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
    haveI := hi.isSplitSubtorus.mono
    haveI := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
    let P : ObjectProperty Q.FullSubcategory := fun X =>
      IsCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
        (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter hG hi hν)
        (canonicalStandardUnipotent_isClosed hG i ν hi hν) X.obj
    Nonempty (P.ι.op ⋙ B ≅ P.ι.op ⋙ rationalFiniteLengthContragredient.{u,max (u+1) v} hG)

end Langlands.Aubert.General.RationalPointFamily
