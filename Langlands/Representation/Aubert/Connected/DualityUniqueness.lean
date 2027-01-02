import Langlands.Representation.Aubert.Connected.FamilyAdjunction
import Langlands.Representation.Aubert.Connected.BernsteinAction
import Langlands.CategoryTheory.CounitDescent

/-! # Connected uniqueness relative to prescribed induction comparisons -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected

open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CategoryTheory.AdjunctionLift

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

/-- Test a proposed characterization of the Aubert or Bernstein action by
comparison on cuspidal inductions. On each rank one must test all morphisms
between the induced objects, including the maps outside the inducing category. -/
def RationalDualityUniquenessStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)],
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let C := (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory
    let j := fun t => rationalRankInclusion.{u,v} hG i ν hi hν t
    let I := fun t => inductionSum.{u,v} hG i ν hi hν t
    let A := rationalAubertAction.{u,v} hG i ν hi hν
    (∀ (F : C ⥤ C) [F.Additive] [PreservesFiniteColimits F]
      (cmpA : ∀ t, I t ⋙ j t ⋙ F ≅ I t ⋙ j t ⋙ A),
      (∀ t, NaturalOnImage (i := I t) (cmpA t)) ↔
        ∃! iso : F ≅ A, ∀ t, Functor.isoWhiskerLeft (I t) (Functor.isoWhiskerLeft (j t) iso) = cmpA t) ∧
    (∀ (hfin : RationalRegularExtFiniteLength.{u,v} hG),
      let B := (rationalBernsteinAction hG i hi hfin).rightOp
      ∀ (D : C ⥤ Cᵒᵖ) [D.Additive] [PreservesFiniteColimits D]
        (cmpB : ∀ t, I t ⋙ j t ⋙ D ≅ I t ⋙ j t ⋙ B),
        (∀ t, NaturalOnImage (i := I t) (cmpB t)) ↔
          ∃! iso : D ≅ B, ∀ t, Functor.isoWhiskerLeft (I t) (Functor.isoWhiskerLeft (j t) iso) = cmpB t)

end Langlands.Aubert.General.RationalPointFamily.Connected
