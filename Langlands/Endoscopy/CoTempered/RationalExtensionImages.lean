import Langlands.Endoscopy.CoTempered.RationalInductionLabels
import Langlands.Endoscopy.CoTempered.DualImageBlocks

/-! # Transport on the dual labels of an extension system -/

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v j

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure

variable {L : LocalGroup.{u}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
    (e : κ ≃ E.chart.Roots) (I : L.ExtensionSystem.{u,max (u+1) v} κ (extensionData C Z e))

namespace AssembledComparison
variable {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.AssembledComparison C (Z.correction D) (SmoothRep.pullback b (SmoothRep.of σ hs)) X)
    (a : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)

/-- The splitting with each summand assigned its actual full dual label. -/
def extensionImages : DualImages S X.representation
    (fun i => (L.model (I.models.dual (a i))).representation) :=
  J.centerImages Z I.models L.identityHaar S b hs a (fun i => I.models.dual (a i)) src
    (fun _ => rfl) (fun i => J.matchesFamily.extensionTerms Z e I (a i))

local notation "P" => J.extensionImages Z e I S b hs a src

theorem extensionImages_mapTotal (f : σ.IntertwiningMap σ) :
    (P).mapTotal f = J.operator.transport J.operator
      ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩ :=
  J.centerImages_mapTotal Z I.models L.identityHaar S b hs a (fun i => I.models.dual (a i)) src
    (fun _ => rfl) (fun i => J.matchesFamily.extensionTerms Z e I (a i)) f

variable {T : Type u} [Group T] [TopologicalSpace T]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ T)}
    (N : Q.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).FullSubcategory)
    [N.Additive] [N.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom))
    (hR : Function.Bijective R)

local notation "M" => J.model N B R hR

/-- The comparison on the entire sum is the one used in the operator model. -/
theorem extensionImages_total (x : J.matchesFamily.assembled.{u,v}.obj
    (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (P).total x = (J.terminal N B R hR).comparison x :=
  J.centerImages_total Z I.models L.identityHaar S b hs a (fun i => I.models.dual (a i)) src
    (fun _ => rfl) (fun i => J.matchesFamily.extensionTerms Z e I (a i)) N B R hR x

/-- For each full endomorphism the lift of its connected transport can be
chosen to be the map on the specified dual images. -/
theorem extensionImages_restrict (f : σ.IntertwiningMap σ) :
    dualMap (M).D (M).ι (M).ι
      (restrictHom (M).Q (M).restrict (M).temperedSmooth (M).temperedMem
        (M).temperedSmooth (M).temperedMem ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩) =
      restrictHom (M).Q (M).restrict (M).smooth (M).mem (M).smooth (M).mem ((P).mapTotal f) := by
  rw [J.extensionImages_mapTotal Z e I S b hs a src f]
  exact J.restrict_transport J ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩

/-- The connected comparison sends the projector onto the original summand
to the restriction of the projector onto the labelled dual summand. -/
theorem extensionImages_projector (i : Y) :
    let f := (S.inc i).comp (S.proj i)
    dualMap (M).D (M).ι (M).ι
      (restrictHom (M).Q (M).restrict (M).temperedSmooth (M).temperedMem
        (M).temperedSmooth (M).temperedMem ⟨f.toLinearMap, fun x => f.isIntertwining' (b x)⟩) =
      restrictHom (M).Q (M).restrict (M).smooth (M).mem (M).smooth (M).mem
        (((P).inclusion i).comp ((P).projection i)) := by
  rw [← (P).mapTotal_projector i]
  exact J.extensionImages_restrict Z e I S b hs a src N B R hR ((S.inc i).comp (S.proj i))

end AssembledComparison
end Langlands.Endoscopy.CoTempered.RationalRealization
