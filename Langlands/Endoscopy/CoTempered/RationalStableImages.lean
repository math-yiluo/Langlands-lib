import Langlands.Endoscopy.CoTempered.RationalStableOpposite
import Langlands.Endoscopy.CoTempered.ComponentSplitTrace
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-! # Summand images for a stable comparison with multiplicity-free restriction -/

noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
universe u v j j'

namespace Langlands.Endoscopy.CoTempered.RationalRealization.RestrictedComparison
open Langlands.Endoscopy.Classification Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
variable {L : LocalGroup.{u}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots} {t : ℕ}
    {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {Y : Type j} [Fintype Y] {U : Y → Type (max (u+1) v)} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    (b : L.X ≃ₜ* G) (hs : IsSmooth σ) {X : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (J : E.RestrictedComparison.{u,v} C t (SmoothRep.pullback b (SmoothRep.of σ hs)) X)
    (M : L.AubertModels.{u,max (u+1) v}) (a c : Y → L.Irr.{u,max (u+1) v})
    (src : ∀ i, Representation.Equiv ((τ i).comp b.toMonoidHom) (L.model (a i)).representation)
    (label : ∀ i, M.dual (a i) = c i)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (parts : ∀ i, E.Assignment.{u,v} C t M (a i) χ)
    [SigmaCompactSpace L.identity.toSubgroup]
    {Y' : Type j'} [Fintype Y'] {U' : Y' → Type (max (u+1) v)} [∀ i, AddCommGroup (U' i)]
    [∀ i, Module ℂ (U' i)] {τ' : ∀ i, Representation ℂ L.X (U' i)}
    (S' : Summands X.representation τ')
    (irr : ∀ i, Representation.IsIrreducible ((τ' i).comp L.identity.toSubgroup.subtype))
    (distinct : ∀ i k, Nonempty (Representation.Equiv ((τ' i).comp L.identity.toSubgroup.subtype)
      ((τ' k).comp L.identity.toSubgroup.subtype)) → i = k)
    (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]
    (tr : ComponentFamily.TraceAgreement D ν
      ((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj
        (SmoothRep.pullback b (SmoothRep.of σ hs))).representation X.representation (χ D.ε : ℂ))

/-- The trace test uses the splitting on the target. The images use the
prescribed assignment on each irreducible of the source. -/
def images : DualImages S X.representation (fun i => (L.model (c i)).representation) :=
  DualImages.ofCommonCharacter S M b
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) hs X.representation
    a c (fun i => L.model (a i)) src label χ (ComponentAssignment.open_kernel D χ hχ)
    (J.reference.part S b hs M a src χ hχ parts)
    (ComponentFamily.equivOfSplitTrace D S' (SmoothRep.equivOfIso J.iso) ν irr distinct χ hχ tr)

variable [E.aubertAction.{u,v}.Faithful]
    {Z : Type u} [Group Z] [TopologicalSpace Z]
    {Q : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z)}
    (I : Q.FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : Representation.IntertwiningMap (σ.comp b.toMonoidHom) (σ.comp b.toMonoidHom))
    (hR : Function.Bijective R)

/-- The operator and the summand maps use the very same connected comparison. -/
theorem images_total (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj
    (SmoothRep.pullback b (SmoothRep.of σ hs))) :
    (J.images S b hs M a c src label χ hχ parts S' irr distinct ν tr).total x =
      (J.terminal I B R hR).comparison x :=
  (J.terminal_apply I B R hR x).symm

/-- Endomorphism transport only needs a multiplicity-free connected
splitting. Its summands need not be stable under the outside involution. -/
theorem fullEndomorphisms {δ : ∀ i, Representation ℂ L.identity.toSubgroup (U' i)}
    (T : Summands (X.representation.comp L.identity.toSubgroup.subtype) δ)
    (simple : ∀ i, (δ i).IsIrreducible)
    (sep : ∀ i k, Nonempty ((δ i).Equiv (δ k)) → i = k) :
    (J.model I B R hR).FullEndomorphisms := by
  apply (J.terminal I B R hR).fullEndomorphisms_of_distinct D
    (fun x hx => ⟨⟨x,hx⟩, rfl⟩) (inferInstanceAs
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} L.identity.toSubgroup).IsStableUnderRetracts)
    T simple sep
  intro i
  exact Renard.Smooth.sigmaCompact_irreducible_rank_le_aleph0 _
    (isSmooth_of_injective (T.inc i) (Function.LeftInverse.injective (T.retract i))
      (SmoothRep.restrictSubgroup L.identity.toSubgroup X).isSmooth) (simple i)

end Langlands.Endoscopy.CoTempered.RationalRealization.RestrictedComparison
