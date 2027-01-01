import Langlands.Representation.Aubert.Connected.FiniteParabolic
import Langlands.Representation.Aubert.Connected.RationalStableCell

/-! # Rational open-cell units and restriction to finite length -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected.Finite
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "zK" => standardCocharacterForDuality i ν standardCocharacter hG hi hν K
local notation "DS" => rationalStandardCellChart hG i ν hi hν K (Subtype.val zK) (Subtype.property zK)
local notation "DO" => rationalOppositeCellChart hG i ν hi hν K (Subtype.val zK) (Subtype.property zK)

section Restrict
variable {B H : Type u} [Group B] [TopologicalSpace B] [Group H] [TopologicalSpace H]
  (F : SmoothRep.{0,u,max (u+1) v} ℂ B ⥤ SmoothRep.{0,u,max (u+1) v} ℂ H)
  (R : SmoothRep.{0,u,max (u+1) v} ℂ H ⥤ SmoothRep.{0,u,max (u+1) v} ℂ B)
  (hF : PreservesFiniteLength F) (hR : PreservesFiniteLength R)

private def restrictUnit (ι₀ : 𝟭 _ ⟶ F ⋙ R) :
    𝟭 _ ⟶ finiteLengthAction F hF ⋙ finiteLengthAction R hR where
  app A := ObjectProperty.homMk (ι₀.app A.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (ι₀.naturality f.hom)

private def restrictAdj (a : F ⊣ R) : finiteLengthAction F hF ⊣ finiteLengthAction R hR :=
  a.restrictFullyFaithful (finiteLengthProperty _).fullyFaithfulι
    (finiteLengthProperty _).fullyFaithfulι (Iso.refl _) (Iso.refl _)

private theorem restrictAdj_unit (a : F ⊣ R) (ι₀ : 𝟭 _ ⟶ F ⋙ R) (ha : a.unit = ι₀) :
    (restrictAdj F R hF hR a).unit = restrictUnit F R hF hR ι₀ := by
  refine NatTrans.ext (funext fun A => ObjectProperty.hom_ext _ ?_)
  have he := a.map_restrictFullyFaithful_unit_app
    (L := finiteLengthAction F hF) (R := finiteLengthAction R hR)
    (finiteLengthProperty _).fullyFaithfulι (finiteLengthProperty _).fullyFaithfulι
    (Iso.refl _) (Iso.refl _) A
  refine he.trans ?_
  change a.unit.app A.obj ≫ R.map (𝟙 (F.obj A.obj)) ≫ 𝟙 (R.obj (F.obj A.obj)) = ι₀.app A.obj
  rw [R.map_id, Category.comp_id, ha]
  exact Category.comp_id _

private def restrictCounit (ε₀ : R ⋙ F ⟶ 𝟭 _) :
    finiteLengthAction R hR ⋙ finiteLengthAction F hF ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk (ε₀.app X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (ε₀.naturality f.hom)

private theorem restrictAdj_counit (a : F ⊣ R) :
    (restrictAdj F R hF hR a).counit = restrictCounit F R hF hR a.counit := by
  refine NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ ?_)
  have he := a.map_restrictFullyFaithful_counit_app
    (L := finiteLengthAction F hF) (R := finiteLengthAction R hR)
    (finiteLengthProperty _).fullyFaithfulι (finiteLengthProperty _).fullyFaithfulι
    (Iso.refl _) (Iso.refl _) X
  refine he.trans ?_
  change 𝟙 (F.obj (R.obj X.obj)) ≫ F.map (𝟙 (R.obj X.obj)) ≫ a.counit.app X.obj = a.counit.app X.obj
  rw [F.map_id, Category.id_comp, Category.id_comp]
end Restrict


/-- The open-cell map for standard induction on all finite-length inducing objects. -/
def cellUnit : 𝟭 (Reps.{u,v} hL) ⟶
    induction.{u,v} hG i ν hi hν K ⋙ oppositeJacquet.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [induction, oppositeJacquet]
  refine restrictUnit _ _ _ _ ?_
  exact (DS).unit.{u,max (u+1) v}

/-- Restrict the prescribed chart adjunction along the two full inclusions. -/
def cellSecondOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    induction.{u,v} hG i ν hi hν K ⊣ oppositeJacquet.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [induction, oppositeJacquet]
  refine restrictAdj _ _ _ _ ?_
  exact (standardCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart

theorem cellSecondOf_unit (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (cellSecondOf.{u,v} hG i ν hi hν K h).unit = cellUnit.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [cellSecondOf, cellUnit]
  refine restrictAdj_unit _ _ _ _ _ _ ?_
  exact (standardCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart_unit

/-- The restricted counit of the same smooth adjunction. -/
def cellCounitOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    oppositeJacquet.{u,v} hG i ν hi hν K ⋙ induction.{u,v} hG i ν hi hν K ⟶ 𝟭 _ := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [induction, oppositeJacquet]
  refine restrictCounit _ _ _ _ ?_
  exact (standardCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart.counit

theorem cellSecondOf_counit (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (cellSecondOf.{u,v} hG i ν hi hν K h).counit = cellCounitOf.{u,v} hG i ν hi hν K h := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [cellSecondOf, cellCounitOf]
  exact restrictAdj_counit _ _ _ _ _

/-- The open-cell map for opposite induction on all finite-length inducing objects. -/
def oppositeCellUnit : 𝟭 (Reps.{u,v} hL) ⟶
    oppositeInduction.{u,v} hG i ν hi hν K ⋙ jacquet.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [oppositeInduction, jacquet]
  refine restrictUnit _ _ _ _ ?_
  exact (DO).unit.{u,max (u+1) v}

/-- Restrict the opposite chart adjunction along the same inclusions. -/
def oppositeCellSecondOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    oppositeInduction.{u,v} hG i ν hi hν K ⊣ jacquet.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [oppositeInduction, jacquet]
  refine restrictAdj _ _ _ _ ?_
  exact (oppositeCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart

theorem oppositeCellSecondOf_unit (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (oppositeCellSecondOf.{u,v} hG i ν hi hν K h).unit = oppositeCellUnit.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [oppositeCellSecondOf, oppositeCellUnit]
  refine restrictAdj_unit _ _ _ _ _ _ ?_
  exact (oppositeCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart_unit

/-- The restricted counit for opposite induction. -/
def oppositeCellCounitOf (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    jacquet.{u,v} hG i ν hi hν K ⋙ oppositeInduction.{u,v} hG i ν hi hν K ⟶ 𝟭 _ := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [oppositeInduction, jacquet]
  refine restrictCounit _ _ _ _ ?_
  exact (oppositeCellComparisonOf.{u,v} hG i ν hi hν K (zK).val (zK).property h).inChart.counit

theorem oppositeCellSecondOf_counit (h : CellSecondAdjunctionStatement.{u,max (u+1) v}) :
    (oppositeCellSecondOf.{u,v} hG i ν hi hν K h).counit = oppositeCellCounitOf.{u,v} hG i ν hi hν K h := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  dsimp only [oppositeCellSecondOf, oppositeCellCounitOf]
  exact restrictAdj_counit _ _ _ _ _

end Langlands.Aubert.General.RationalPointFamily.Connected.Finite
