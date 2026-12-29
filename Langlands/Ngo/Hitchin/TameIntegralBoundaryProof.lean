import Langlands.Ngo.Hitchin.TameIntegralBoundary
import Langlands.Ngo.Local.CentreCokernelProof
import Langlands.Ngo.Local.PicardDualProof

/-! # Construction of the integral boundary from tame evaluation -/

noncomputable section
universe u w t r z
open CategoryTheory AlgebraicGeometry Multiplicative Representation
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Loop
open Langlands.LocalField.TameLaurent
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The auxiliary image gives a quotient in the right universe. The centre
criterion suffices to transport the dual description to this quotient. -/
private theorem liftedQuotient (R : BasedDatum.{w,u,u}) {I : Type t} [Group I]
    (π : I →* R.datum.weylGroup) {k : Type u} [Field k] (j : CentreTorsionEquiv R π k)
    (hcentre : ∀ m, coinvariantMap R π m = 0 ↔ ∃ a, centreToCoinvariants R π j a = ofAdd m) :
    ∃ (B C : GrpCat.{u+1}) (p : B →* C) (e : B ≃* Multiplicative (cocharacterRep R π).Coinvariants),
      Function.Surjective p ∧ (∀ x, p x = 1 ↔ coinvariantMap R π (e x).toAdd = 0) ∧
      RealizesPicardDual.{w,u,t,u+1,u+1,z} R π j p e := by
  let M := (cocharacterRep R π).Coinvariants
  let B := GrpCat.of (ULift.{u+1} (Multiplicative M))
  let C := GrpCat.of (ULift.{u+1} (Multiplicative (auxiliaryImage R π)))
  let e : B ≃* Multiplicative M := MulEquiv.ulift
  let d : C ≃* Multiplicative (auxiliaryImage R π) := MulEquiv.ulift
  let q : M →+ auxiliaryImage R π := (coinvariantMap R π).toAddMonoidHom.rangeRestrict
  let p := d.symm.toMonoidHom.comp (q.toMultiplicative.comp e.toMonoidHom)
  have hq : Function.Surjective q := AddMonoidHom.rangeRestrict_surjective _
  have hqk (m : M) : q m = 0 ↔ coinvariantMap R π m = 0 := Subtype.ext_iff
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨m, hm⟩ := hq (d y).toAdd
    exact ⟨e.symm (ofAdd m), congrArg (fun x => d.symm (ofAdd x)) hm⟩
  have hk (x : B) : p x = 1 ↔ coinvariantMap R π (e x).toAdd = 0 := by
    exact (d.injective.eq_iff.symm.trans ofAdd.injective.eq_iff).trans (hqk _)
  refine ⟨B, C, p, e, hp, hk, small_of_injective e.injective,
    small_of_injective d.injective, ⟨d, fun _ => rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d' hd'
    apply MulEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hp y
    exact hd' x
  · intro x
    refine (hk x).trans ((hcentre _).trans ?_)
    exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg e.symm ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg e ha⟩⟩
  all_goals
    have hdual := picardDual.{w,u,t,z} R π
    obtain ⟨_, ⟨_, himm, hfield, hcomplex, hann⟩, _⟩ := hdual.2 q hq hqk
  · intro K _ _ κ
    refine Iff.trans ?_ (hfield κ)
    apply d.monoidHomCongrLeftEquiv.existsUnique_congr
    intro χ
    rfl
  · intro κ
    refine Iff.trans ?_ (hcomplex κ)
    apply d.monoidHomCongrLeftEquiv.existsUnique_congr
    intro χ
    rfl
  · intro A
    let c' : Additive (DiagonalComponents k (R.X ⧸ Q R)) →+ M :=
      (centreToCoinvariants R π j).toAdditiveLeft
    have h₀ := hdual.1 (AddMonoidHom.id M) Function.bijective_id A
    have hc (m : M) : q m = 0 ↔ ∃ a, c' a = m := (hqk m).trans (hcentre m)
    have h := @hann M (Additive (DiagonalComponents k (R.X ⧸ Q R))) _ _
      (AddMonoidHom.id M) q c' Function.bijective_id rfl hc A
    exact ⟨h₀.2.1, h.1, (himm A).2.1, h.2.1, h₀.2.2, h.2.2⟩

/-- The integral value on a section depends only on its reduction component.
The chosen central sections detect its image. -/
theorem tameIntegralBoundary : TameIntegralBoundaryStatement.{u,w,t,r,z} := by
  intro k L _ _ _ _ _ _ _ c ζ σ hζ hσ R I _ π s hs hn G _ _
  let _ := discResidue k
  intro A ev sec hsur hsec hneutral
  obtain ⟨⟨f, hf, _⟩, _, ht⟩ := tameCentreImage c ζ σ hζ hσ R π s hs hn
  obtain ⟨j, ⟨hj, _⟩, _⟩ := (centreCokernel c ζ σ hζ hσ R π s hs hn).2
  let val := f.comp ev
  refine ⟨val, ?_, fun x n => hf.2.2 (ev x) n⟩
  have hc (m) : coinvariantMap R π m = 0 ↔ ∃ a, centreToCoinvariants R π j a = ofAdd m := by
    refine ((ht f hf).1 m).trans ?_
    constructor
    · rintro ⟨χ, hχ⟩
      exact ⟨_, ((hj f hf).2 χ).trans hχ⟩
    · rintro ⟨a, ha⟩
      obtain ⟨χ, rfl⟩ := diagonalComponentProjection_surjective a
      exact ⟨χ, ((hj f hf).2 χ).symm.trans ha⟩
  obtain ⟨B, C, p, e, hp, hk, he⟩ := liftedQuotient.{u,w,t,z} R π j hc
  let g := reductionComponent k G
  have hg : Function.Surjective g := hsur.of_comp
  let v := e.symm.toMonoidHom.comp (val.comp (sectionLoop G))
  have hker : g.ker ≤ v.ker := by
    intro a ha
    have h : val (sectionLoop G a) = 1 := (hf.2.1 _).mpr (hneutral a ha)
    exact (congrArg e.symm h).trans (map_one e.symm)
  let δ := g.liftOfSurjective hg ⟨v, hker⟩
  have hδ (a) : e (δ (g a)) = val (sectionLoop G a) := by
    have h : δ (g a) = v a := g.liftOfRightInverse_comp_apply _ _ ⟨v, hker⟩ a
    exact (congrArg e h).trans (e.apply_symm_apply _)
  refine ⟨B, C, δ, p, e, j, hp, ?_, hδ, he⟩
  intro x
  refine (hk x).trans (((ht f hf).1 _).trans ?_)
  have hcentral (χ) : e (δ (g (sec χ))) = f (tameCentre R s σ χ) :=
    (hδ (sec χ)).trans (congrArg f (hsec χ))
  constructor
  · rintro ⟨χ, hχ⟩
    exact ⟨_, e.injective ((hcentral χ).trans hχ)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨χ, hχ⟩ := hsur a
    exact ⟨χ, (hcentral χ).symm.trans (congrArg (fun b => e (δ b)) hχ)⟩

end Langlands.Ngo.Hitchin
