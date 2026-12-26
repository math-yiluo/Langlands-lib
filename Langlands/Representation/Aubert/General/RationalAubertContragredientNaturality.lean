import Langlands.Representation.Aubert.General.RationalAubertFunctor
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient

/-! # Natural commutation of the connected Aubert functor with the contragredient -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

/-- Natural commutation of the connected Aubert functor with the smooth
contragredient on finite-length representations: `D_G(X^∨) ≅ (D_G X)^∨`,
naturally in the finite-length complex smooth representation `X` of `G(k)`. -/
def RationalAubertContragredientNaturalCommutationStatement : Prop :=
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
    Nonempty
      ((SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι.op ⋙
          SmoothRep.contragredientFunctor ⋙ rationalAubertFunctor.{u, v} hG i ν hi hν ≅
        (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι.op ⋙
          (rationalAubertFunctor.{u, v} hG i ν hi hν).op ⋙ SmoothRep.contragredientFunctor)

end Langlands.Aubert.General.RationalPointFamily
