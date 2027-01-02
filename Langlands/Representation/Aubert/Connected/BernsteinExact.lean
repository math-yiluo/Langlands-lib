import Langlands.Representation.Aubert.Connected.BernsteinAction

/-! # Exactness and irreducibility for regular Ext on finite length -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- Linearity, reversal of short exact sequences on actual maps, and preservation
of irreducibility on the full finite-length category. -/
def RationalBernsteinExactStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (hfin : RationalRegularExtFiniteLength.{u,v} hG),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Q := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
    let B := rationalBernsteinAction hG i hi hfin
    B.Additive ∧ B.Linear ℂ ∧
    (∀ {X Y Z : Q.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsShortExact (hom f.hom) (hom g.hom) →
      IsShortExact (hom (B.map g.op).hom) (hom (B.map f.op).hom)) ∧
    (∀ X : Q.FullSubcategory, X.obj.IsIrreducible → (B.obj (op X)).obj.IsIrreducible)

end Langlands.Aubert.General.RationalPointFamily
