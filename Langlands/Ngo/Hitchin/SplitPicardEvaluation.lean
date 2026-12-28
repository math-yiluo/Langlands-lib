import Langlands.Ngo.Hitchin.RotatingBranch

/-! # Split Picard component formulas from geometric evaluation -/

noncomputable section
universe u v w e
open CategoryTheory AlgebraicGeometry SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme Langlands.AlgebraicGeometry
open Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

/-- The two component formulas follow from the marked sheet comparisons,
    a disc centre and compatible evaluations over geometric parameters with
    nonempty regular locus. Only the Weyl group order must be invertible. -/
def SplitPicardEvaluationStatement : Prop :=
  DiscBranchStatement.{u} → RotatingBranchStatement.{u,max u v w} →
  DiscParameterStatement.{u,u,u} → DiscSheetStatement.{u,max u v w} →
  TameBranchExtensionStatement.{u,max u v w,u,w,u} → TameSheetCentreStatement.{u,u,w} →
  NeutralDivisionStatement.{u,u,u} → SheetRotationStatement.{u,max u v w,u,w,u} →
  MarkedTameSheetsStatement.{u,v,w} → MarkedPicardSheetsStatement.{u,v,w,e} →
  ∀ (R : BasedDatum.{w,u,u}) {Θ : Type v} [Group Θ] [Finite Θ] [Finite R.datum.weylGroup]
    (δ : Θ →* R.datum.Aut) {B : Scheme.{u}} {X : Over B}
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    [IsFinite π.left] [IsFinite P.hom] [Etale (π.left ∣_ rs)] [Etale P.hom]
    [Surjective (π.left ∣_ rs)] [Surjective P.hom]
    {J J' : CommGroupScheme C.left} [Smooth J.X.hom] [Smooth J'.X.hom] [IsAffineHom J.X.hom]
    (i : J' ⟶ J), IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
  ∀ (H : RegularTorusChart rs π P J R.X) (H' : RegularTorusChart rs π P J' R.X)
    {W : GroupScheme X.left} {F : DeckSections P W (weylAction δ)}
    {α : W.SchemeAction T} {hπ : α.IsInvariant π},
    SimplyTransitiveOver X rs π α → F.IsSplitting → H.RespectsDeck δ F α hπ →
    CompatibleTorusCharts i H' H →
    H.HasDiscCentre R →
    (∀ (k : Type u) [Field k] (_ : Spec (.of k) ⟶ B), IsUnit (Nat.card R.datum.weylGroup : k)) →
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ B)
      (a : Parameter X C (Over.mk s)), (regularOpen X rs a : Set (family X (Over.mk s)).left).Nonempty →
      ∃ ev : TorusEvaluation X π P J R.X a, ev.RespectsDeck δ F α hπ ∧ ev.Extends H) →
    ∀ (K : Type e) [Field K] [IsAlgClosed K],
      SplitPicardFormulas X R.datum H F α hπ H' (cameralRepresentation δ)
        (cameralReflectionSubgroup δ (K := K))

end Langlands.Ngo.Hitchin
