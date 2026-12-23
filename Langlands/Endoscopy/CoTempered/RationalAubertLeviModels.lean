import Langlands.Endoscopy.CoTempered.RationalTerminalOpposite
import Langlands.Endoscopy.CoTempered.RationalAubertDualIso
import Langlands.Endoscopy.CoTempered.AubertInductionModels

/-! # Opposite induction for a concrete model of the Levi factor -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v
namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeParabolicData
open Aubert.General.RationalPointFamily SmoothRep

private def liftTransport {A B : Type u} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B]
    (p : SmoothRep.{0,u,v} ℂ A ⥤ SmoothRep.{0,u,v} ℂ B)
    (L : SmoothRep.{0,u,v} ℂ A ⥤ SmoothRep.{0,u,v} ℂ A)
    (M : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ B)
    (hp : PreservesFiniteLength p) (hL : PreservesFiniteLength L)
    (hM : PreservesFiniteLength M) (a : p ⋙ M ≅ L ⋙ p) :
    finiteLengthAction p hp ⋙ finiteLengthAction M hM ≅
      finiteLengthAction L hL ⋙ finiteLengthAction p hp :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (a.app X.obj))
    (fun f => ObjectProperty.hom_ext _ (a.hom.naturality f.hom))

private def changeCoefficients {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (p : A ⥤ B) (I J : B ⥤ C) (L : A ⥤ A) (M : B ⥤ B) (D : C ⥤ C)
    (a : p ⋙ M ≅ L ⋙ p) (b : I ⋙ D ≅ M ⋙ J) :
    (p ⋙ I) ⋙ D ≅ L ⋙ p ⋙ J :=
  Functor.isoWhiskerLeft p b ≪≫ Functor.isoWhiskerRight a J

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {R : RationalRealization F G} (P : OppositeParabolicData R)
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)

/-- Read coefficients for the chosen group `Z` as representations of the literal Levi. -/
abbrev pullLeviAction :=
  finiteLengthAction (pullbackFunctor.{u,u,max (u+1) v} e)
    (pullbackFunctor_preservesFiniteLength e)

/-- Changing the model of the Levi commutes with duality on finite-length objects. -/
def leviActionTransport :
    letI : LinearOrder P.LeviRoots := P.leviChart.rootOrder
    P.pullLeviAction.{u,v} e ⋙ P.leviAubertAction.{u,v} ≅
      (P.realizeLevi e).aubertAction.{u,v} ⋙ P.pullLeviAction.{u,v} e :=
  letI : LinearOrder P.LeviRoots := P.leviChart.rootOrder
  liftTransport (pullbackFunctor.{u,u,max (u+1) v} e)
    (P.realizeLevi e).aubertFunctor.{u,v} P.leviAubertFunctor.{u,v}
    (pullbackFunctor_preservesFiniteLength e)
    (P.realizeLevi e).aubertFunctor_preservesFiniteLength.{u,v}
    P.leviAubertFunctor_preservesFiniteLength.{u,v} (P.leviTransport.{u,v} e)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Normalized induction of finite-length representations presented on `Z`. -/
abbrev realizedInductionAction :=
  P.pullLeviAction.{u,v} e ⋙ P.inductionAction.{u,v}

/-- Opposite normalized induction in the same coordinates on the Levi. -/
abbrev realizedOppositeInductionAction :=
  P.pullLeviAction.{u,v} e ⋙ P.oppositeInductionAction.{u,v}

/-- The finite-length comparison with both duals evaluated in their rational realizations. -/
def realizedOppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    P.realizedInductionAction.{u,v} e ⋙ R.aubertAction.{u,v} ≅
      (P.realizeLevi e).aubertAction.{u,v} ⋙ P.realizedOppositeInductionAction.{u,v} e :=
  letI : LinearOrder P.LeviRoots := P.leviChart.rootOrder
  changeCoefficients (P.pullLeviAction.{u,v} e) P.inductionAction.{u,v}
    P.oppositeInductionAction.{u,v} (P.realizeLevi e).aubertAction.{u,v}
    P.leviAubertAction.{u,v} R.aubertAction.{u,v}
    (P.leviActionTransport.{u,v} e) (P.oppositeInductionActionIso h)

variable {X Y τw τ : (finiteLengthProperty.{u,max (u+1) v} Z).FullSubcategory}
  {Yt Zt Zc : (finiteLengthProperty.{u,max (u+1) v} G).FullSubcategory}

/-- The `dualE` equation for inducing representations and prescribed rational dual pairs
on `Z`, with a preassigned target identification `ιZ` in the ambient group. -/
theorem dualMap_realizedOppositeInduction (h : RationalAubertOppositeInductionStatement.{u,v})
    (ιZ : R.aubertAction.obj Zt ≅ Zc)
    (a : Yt ≅ (P.realizedInductionAction e).obj X)
    (b : Zt ≅ (P.realizedInductionAction e).obj Y)
    (hx : (P.realizeLevi e).IsAubertDual X.obj τw.obj)
    (hy : (P.realizeLevi e).IsAubertDual Y.obj τ.obj)
    (E : Yt ⟶ Zt) (f : X ⟶ Y)
    (hf : E ≫ b.hom = a.hom ≫ (P.realizedInductionAction e).map f) :
    let N := P.realizedOppositeInductionIso e h
    let iX : (P.realizeLevi e).aubertAction.obj X ≅ τw := (P.realizeLevi e).aubertActionIso hx
    let iY : (P.realizeLevi e).aubertAction.obj Y ≅ τ := (P.realizeLevi e).aubertActionIso hy
    dualMap R.aubertAction (inducedDualModelIso N a iX)
        (ιZ ≪≫ inducedDualTargetIso N ιZ b iY) E =
      (P.realizedOppositeInductionAction e).map
        (dualMap (P.realizeLevi e).aubertAction iX iY f) := by
  intro N iX iY
  exact dualMap_inducedDualTargetIso N ιZ a b iX iY E f hf

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeParabolicData
