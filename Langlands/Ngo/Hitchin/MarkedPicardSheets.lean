import Langlands.Ngo.Hitchin.TameSheetLoop
import Langlands.Ngo.Hitchin.SplitComponentInertia
import Langlands.Ngo.Hitchin.ComponentFixedMap
import Langlands.Ngo.Hitchin.MarkedPicardModels
import Langlands.Ngo.Hitchin.PointedPicardExtension
import Langlands.Ngo.Hitchin.CameralRepresentation
import Langlands.GroupScheme.IdentityComponent

/-! # Marked Picard component formulas from tame sheets -/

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
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] SplitComponent.noeth

/-- Over the marked component, one evaluation on all frames supplies a
compatible tame sheet for each point above the nonregular locus. -/
def SplitComponent.HasTameSheets (R : BasedDatum.{w,u,u})
    {Θ : Type v} [Group Θ] (δ : Θ →* R.datum.Aut)
    {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    {J : CommGroupScheme C.left} (H : RegularTorusChart rs π P J R.X)
    {k : Type u} [Field k] [IsAlgClosed k]
    {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
    {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {W : GroupScheme X.left} {F : DeckSections P W (weylAction δ)}
    {α : W.SchemeAction T} {hπ : α.IsInvariant π}
    {L : Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) ×
      Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ))}
    (A : SplitComponent X π F α hπ a t r L) : Prop :=
  ∃ (ev : TorusEvaluation X π P J R.X a) (hev : ev.RespectsDeck δ F α hπ), ev.Extends H ∧
    ∀ [Smooth (centralizer X J a).X.hom] [IsAffineHom (centralizer X J a).X.hom]
      [Fintype L.2] {I : Type u} [Fintype I]
      {J₁ K V : CommGroupScheme (family X (Over.mk s)).left}
      [IsAffineHom J₁.X.hom] [Smooth J₁.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
      (E : UnitRestriction A.projection.left J₁) (U : PowerCoordinates J₁ K I)
      (b : Module.Basis I ℤ R.Y) (Q : PowerCoordinates K V L.2)
      (Z : Q.NeutralNorm (A.fixedAction δ E U b)) [IsAffineHom Z.fixed.group.X.hom]
      (D : NeutralKernel.Support (X := Over.mk (Hitchin.projection X (Over.mk s))) (centralizer X J a))
      (y : A.exceptional rs) (hy : IsClosed ({y.val} : Set (ComponentDeck.part A.point))),
      (A.stabilizerAt y.val).map L.2.subtype = (A.weylInertiaAt y.val).map inl →
      ∀ (hv : A.projection.left y.val ∈ D.bad) (d : D.Disc ⟨A.projection.left y.val, hv⟩),
        d.HasTameSheet A.projection y.val hy E A.deck U R b
          ((cameralRepresentation δ).comp L.2.subtype) Q Z (A.fixedMap δ E U b Q hev)
          (A.weylInertiaAt y.val)

/-- For a marked geometric fibre, the sheet tests imply both the full and
neutral Picard formulas with their marked cocharacter maps. -/
def MarkedPicardSheetsStatement : Prop :=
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
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {s : Spec (.of k) ⟶ B}
    (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
    (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left),
    IsUnit (Nat.card R.datum.weylGroup : k) → regularAt X rs a x = ⊤ →
    t ≫ π.left = mark X x ≫ a.left → r ≫ P.hom = x.left →
  ∀ {L : Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) ×
      Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ))}
    [IsNoetherian (splitCameralCover X P π a).left]
    (A : SplitComponent X π F α hπ a t r L), A.HasTameSheets R δ H →
  ∀ (K : Type e) [Field K] [IsAlgClosed K],
    SinglePicardFormula X R.datum H a x t r
      (componentDualPoints (cameralRepresentation δ) (cameralReflectionSubgroup δ) L :
        Set (Multiplicative R.Y →* Kˣ)) ∧
    SinglePicardFormula X R.datum H' a x t r
      (Local.fixedDualPoints ((cameralRepresentation δ).comp L.2.subtype) K :
        Set (Multiplicative R.Y →* Kˣ))

end Langlands.Ngo.Hitchin
