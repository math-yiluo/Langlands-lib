import Langlands.Representation.Aubert.General.FiniteLengthAntiEquivalence
import Langlands.Representation.Aubert.General.RationalAubertAdjunction
import Langlands.Representation.Aubert.General.RationalAubertFaceIso

/-! # Equivalence of the connected Aubert action from exactness and adjunction -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

private theorem cancelDual {A : Type u} [Group A] [TopologicalSpace A]
    (D : (finiteLengthProperty.{u,v} A).FullSubcategory ⥤
      (finiteLengthProperty.{u,v} A).FullSubcategory)
    (V : (finiteLengthProperty.{u,v} A).FullSubcategoryᵒᵖ ⥤
      (finiteLengthProperty.{u,v} A).FullSubcategory)
    [D.Faithful] [V.Faithful] [V.rightOp.IsEquivalence]
    (a : (D.op ⋙ V).rightOp ⊣ D.op ⋙ V)
    (hd : ∀ X, repLength (D.obj X).obj.representation = repLength X.obj.representation)
    (hv : ∀ X, repLength (V.obj (.op X)).obj.representation = repLength X.obj.representation) :
    D.IsEquivalence := by
  let e := finiteLengthAntiEquivalence (D.op ⋙ V) a (fun X => (hv (D.obj X)).trans (hd X))
  have : (D ⋙ V.rightOp).IsEquivalence := e.isEquivalence_functor
  exact Functor.isEquivalence_of_comp_right D V.rightOp

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
  [LinearOrder (aubertRoots hG i ν)]

/-- The finite-length Aubert action is fully faithful and essentially surjective. -/
theorem rationalAubertAction_isEquivalence (hex : RationalAubertExactStatement.{u,v}) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (rationalAubertAction.{u,v} hG i ν hi hν).IsEquivalence := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  let V := rationalFiniteLengthContragredient.{u,max (u+1) v} hG
  let e := rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG
  have : V.Faithful := e.faithful_inverse
  have : V.rightOp.IsEquivalence := e.isEquivalence_functor
  have : (rationalAubertAction.{u,v} hG i ν hi hν).Faithful :=
    (hex k G hG T i ν hi hν).2.2.1
  refine cancelDual (rationalAubertAction.{u,v} hG i ν hi hν) V
    (rationalAubertDualAdjunction.{u,v} hG i ν hi hν) ?_ ?_
  · exact fun X => rationalAubertFunctor_length.{u,v} hG i ν hi hν hex X.obj X.property
  · exact fun X => repLength_contragredient (Plancherel.rationalPoint_compactOpenCofinal k G)
      (rationalPointsFiniteLengthAdmissible.{u,max (u+1) v} k G hG) X.obj X.property

/-- An autoequivalence with the given Aubert action as its forward functor. -/
def rationalAubertEquivalence (hex : RationalAubertExactStatement.{u,v}) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory ≌
      (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have := rationalAubertAction_isEquivalence.{u,v} hG i ν hi hν hex
  exact (rationalAubertAction.{u,v} hG i ν hi hν).asEquivalence

end Langlands.Aubert.General.RationalPointFamily
