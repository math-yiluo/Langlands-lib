import Langlands.Representation.Aubert.Connected.BernsteinAction
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient

/-! # Natural commutation of connected Bernstein duality with the smooth dual -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

/-- The finite sum of regular Ext commutes with the smooth contragredient
naturally on the whole finite-length category. The finite-length witness is
the one used to give the Ext functor its codomain. -/
def RationalBernsteinContragredientNaturalCommutationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (hfin : RationalRegularExtFiniteLength.{u,v} hG),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let e := rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG
    let B := rationalBernsteinAction.{u,v} hG i hi hfin
    Nonempty (e.functor ⋙ B ≅ B.rightOp ⋙ e.inverse)

end Langlands.Aubert.General.RationalPointFamily
