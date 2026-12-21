import Langlands.Endoscopy.CoTempered.RationalAubertOppositeInductionTransfer
import Langlands.Endoscopy.CoTempered.RationalMaximal

/-! # Aubert duality under an inner change of chart -/

noncomputable section

open CategoryTheory
universe u v

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Langlands.Endoscopy.Classification Aubert.General
  Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace RationalRealization

variable (D : RationalRealization F G)

/-- The realization with the same chart and the chart isomorphism `y ↦ e(x y x⁻¹)`,
where `e = D.equiv`. -/
def conjugate (x : D.chart.X) : RationalRealization F G where
  chart := D.chart
  equiv := D.conjugated x

theorem conjugated_apply (x y : D.chart.X) : D.conjugated x y = D.equiv (x * y * x⁻¹) :=
  rfl

theorem conjugated_symm_apply (x : D.chart.X) (g : G) :
    (D.conjugated x).symm g = D.equiv.symm (D.equiv x⁻¹ * g * (D.equiv x⁻¹)⁻¹) := by
  apply (D.conjugated x).injective
  rw [ContinuousMulEquiv.apply_symm_apply, conjugated_apply]
  simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  group

/-- The Aubert functor of a realization does not change, up to natural isomorphism, under
an inner change `y ↦ e(x y x⁻¹)` of the chart isomorphism. The isomorphism is the action
of `e(x⁻¹)` before the chart functor and of `x` after it (`innerNatIso`). -/
def aubertFunctorConjugateIso (x : D.chart.X) :
    (D.conjugate x).aubertFunctor.{u,v} ≅ D.aubertFunctor.{u,v} :=
  Functor.isoWhiskerRight (innerNatIso D.equiv (D.conjugated x) x (fun _ => rfl))
      (D.chart.aubertFunctor.{u,v} ⋙ SmoothRep.pullbackFunctor (D.conjugated x).symm) ≪≫
    Functor.isoWhiskerLeft (SmoothRep.pullbackFunctor D.equiv)
      (Functor.isoWhiskerLeft D.chart.aubertFunctor.{u,v}
        (innerNatIso D.equiv.symm (D.conjugated x).symm (D.equiv x⁻¹)
          (D.conjugated_symm_apply x)))

namespace OppositeParabolicData

variable {D} {x : D.chart.X} (R : OppositeParabolicData (D.conjugate x))
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LinearOrder R.LeviRoots]

/-- Theorem B.2.3(5) for parabolic data matched with the chart through the conjugated
isomorphism `y ↦ e(x y x⁻¹)`, stated with the Aubert functor of the original realization
`D`. -/
def conjugateOppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι ⋙ R.inductionFunctor.{u,v} ⋙
        D.aubertFunctor.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι ⋙ R.leviAubertFunctor.{u,v} ⋙
        R.oppositeInductionFunctor.{u,v} :=
  Functor.isoWhiskerLeft (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).ι
      (Functor.isoWhiskerLeft R.inductionFunctor.{u,v} (D.aubertFunctorConjugateIso x).symm) ≪≫
    R.oppositeInductionIso h

/-- The same isomorphism on the full finite-length categories. -/
def conjugateOppositeInductionActionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    R.inductionAction.{u,v} ⋙ D.aubertAction.{u,v} ≅
      R.leviAubertAction.{u,v} ⋙ R.oppositeInductionAction.{u,v} :=
  liftInductionIso (SmoothRep.finiteLengthProperty.{u, max (u+1) v} G)
    (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M)
    D.aubertFunctor_preservesFiniteLength R.leviAubertFunctor_preservesFiniteLength
    R.induction_preservesFiniteLength R.oppositeInduction_preservesFiniteLength
    (R.conjugateOppositeInductionIso h)

/-- The compatibility with maps of inducing representations (the condition `dualE` of
`AubertPiece`) for `conjugateOppositeInductionActionIso`. -/
theorem dualMap_conjugateOppositeInductionActionIso
    (h : RationalAubertOppositeInductionStatement.{u,v})
    {X Y : (SmoothRep.finiteLengthProperty.{u, max (u+1) v} R.M).FullSubcategory}
    (f : X ⟶ Y) :
    dualMap D.aubertAction.{u,v} ((R.conjugateOppositeInductionActionIso h).app X)
        ((R.conjugateOppositeInductionActionIso h).app Y) (R.inductionAction.{u,v}.map f) =
      R.oppositeInductionAction.{u,v}.map (R.leviAubertAction.{u,v}.map f) :=
  dualMap_inductionIso (R.conjugateOppositeInductionActionIso h) f

end OppositeParabolicData

end RationalRealization

end Langlands.Endoscopy.CoTempered
