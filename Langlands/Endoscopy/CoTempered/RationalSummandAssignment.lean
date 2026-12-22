import Langlands.Endoscopy.CoTempered.RationalAssignedOpposite
import Langlands.Endoscopy.CoTempered.ComponentAssignment
import Langlands.Representation.Clifford.Twist

/-! # Recognizing the assigned image of a summand by restriction -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v r

namespace Langlands

namespace Aubert.Twisted.IndexTwo
variable {G : Type u} [Group G] {H : Subgroup G} {D : IndexTwo H}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- Absorb any character of the component group on an exchanged pair. -/
def Support.twistBy (S : D.Support ρ) (χ : G →* ℂˣ) (hχ : H ≤ χ.ker) :
    ρ.Equiv (twist χ ρ) := by
  by_cases h : χ = 1
  · exact equivOfRepresentationEq (by rw [h, twist_one])
  · exact S.twistEquiv.trans (equivOfRepresentationEq (by
      rw [(D.character_eq_or χ hχ).resolve_left h]))

end Aubert.Twisted.IndexTwo

namespace Endoscopy.CoTempered.RationalRealization
open Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.Endoscopy.Classification

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section
variable {H : Type u} [Group H] [TopologicalSpace H] {E : RationalRealization F H}
    {t : ℕ} {A B : SmoothRep.{0,u,max (u+1) v} ℂ H}

theorem rank_of_injection (rA : E.rankProperty.{u,v} t A) (i : B.representation.IntertwiningMap A.representation)
    (hi : Function.Injective i) : E.rankProperty.{u,v} t B := by
  intro π hπ h
  have hπ' := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv.symm π).mpr hπ
  obtain ⟨_,hq⟩ := SmoothRep.exists_isSubquotient_of_jointlyInjective
    (T := fun _ : Unit => A) (X := B) (fun _ => SmoothRep.ofHom i)
    (fun x hx => hi ((hx ()).trans (map_zero i).symm)) hπ'
    ((SmoothRep.subquotient_pullback_right_iff E.equiv).mp h)
  exact rA π hπ ((SmoothRep.subquotient_pullback_right_iff E.equiv).mpr hq)

end

section
variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) {t : ℕ} {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (rA : E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup H A))

/-- One nonzero proper constituent on each side with the signed class
relation in the connected group. -/
def ExchangedDual (E : RationalRealization F H) (A X : SmoothRep.{0,u,max (u+1) v} ℂ G) : Prop :=
  ∃ (S : Subrepresentation (A.representation.comp H.subtype))
    (U : Subrepresentation (X.representation.comp H.subtype)),
    S ≠ ⊥ ∧ S ≠ ⊤ ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧ E.IsAubertDual (firstObject (A := A) S) (firstObject (A := X) U)

include m rA in
theorem Matches.exchanged_assignment (hA : A.IsIrreducible) (hX : X.IsIrreducible)
    (d : E.ExchangedDual.{u,v} A X) (χ : G →* ℂˣ) (hχ : H ≤ χ.ker) :
    Nonempty (((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A).representation.Equiv
      (twist χ X.representation)) := by
  obtain ⟨S,U,hn,hp,un,up,d⟩ := d
  let s := D.restrictionPair hA S hn hp
  have rs := rank_of_injection (B := firstObject (A := A) S) rA s.inc
    (Function.LeftInverse.injective (f := s.inc) (g := s.res) s.retract)
  let a := (m.rankIso.{u,v} t).app ⟨firstObject (A := A) S,rs⟩ ≪≫ (E.iso_of_isAubertDual d).some
  let j := C.assignedPair.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)
    (A := A) (X := X) hA hX S hn hp U un up a
  exact ⟨(SmoothRep.equivOfIso j).trans ((D.restrictionPair hX U un up).proj.twistBy χ hχ)⟩

include m rA in
def Matches.restrictedAssignment
    (d : E.IsAubertDual (SmoothRep.restrictSubgroup H A) (SmoothRep.restrictSubgroup H X)) :
    SmoothRep.restrictSubgroup H
        ((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) ≅
      SmoothRep.restrictSubgroup H X :=
  (C.restriction.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).app A ≪≫
    (m.rankIso.{u,v} t).app ⟨SmoothRep.restrictSubgroup H A,rA⟩ ≪≫ (E.iso_of_isAubertDual d).some

end

section
variable {L : LocalGroup.{u}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) {t : ℕ} (M : L.AubertModels.{u,max (u+1) v})
    (π : L.Irr.{u,max (u+1) v}) (χ : L.X →* ℂˣ)
    (hχ : L.identity.toSubgroup ≤ χ.ker)

/-- The assignment tests on a summand. For a stable restriction the sign
is fixed by the outside character formula. -/
def Assignment (E : RationalRealization F L.identity.toSubgroup) (C : D.TerminalData E.chart.Roots)
    (t : ℕ) (M : L.AubertModels.{u,max (u+1) v}) (π : L.Irr.{u,max (u+1) v}) (χ : L.X →* ℂˣ) : Prop :=
  E.ExchangedDual.{u,v} (L.model π) (M.sharp π) ∨
    (E.IsAubertDual (SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π))
      (SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp π)) ∧
    (SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp π)).IsIrreducible ∧
    M.Computes π ∧
    ∃ a : IsAdmissible
      ((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj (L.model π)).representation,
      ComponentAssignment.OuterFormula D M π χ a)

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
private theorem stable {A : SmoothRep.{0,u,max (u+1) v} ℂ L.X}
    (e : SmoothRep.restrictSubgroup L.identity.toSubgroup A ≅
      SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp π))
    (i : (SmoothRep.restrictSubgroup L.identity.toSubgroup (M.sharp π)).IsIrreducible)
    (c : M.Computes π) (a : IsAdmissible A.representation)
    (o : ComponentAssignment.OuterFormula D M π χ a) (hc : L.identity.toSubgroup ≤ χ.ker) :
    Nonempty (A.representation.Equiv (twist χ (M.sharp π).representation)) := by
  let f := SmoothRep.equivOfIso e
  have ir := FiniteRepresentation.SplitDegree.isIrreducible_of_comp A.representation
    L.identity.toSubgroup.subtype (Clifford.isIrreducible_of_equiv f.symm i)
  have hn : f.toIntertwiningMap ≠ 0 := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule A.representation).mp ir
    have : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) A.representation.asModule
    obtain ⟨x,hx⟩ := exists_ne (0 : A)
    intro h
    apply hx
    apply f.injective
    change f.toIntertwiningMap x = f.toIntertwiningMap 0
    rw [h]
    rfl
  exact (ComponentAssignment.assigned_iff D M π c χ hc a ir f.toIntertwiningMap hn).mpr o

include m hχ in
theorem Matches.assignment
    (rπ : E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)))
    (d : E.Assignment.{u,v} C t M π χ) :
    Nonempty (((C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj
      (L.model π)).representation.Equiv (twist χ (M.sharp π).representation)) := by
  rcases d with d | ⟨d,i,c,a,o⟩
  · exact m.exchanged_assignment rπ π.val.exists_eq.choose_spec.choose (M.irreducible π) d χ hχ
  · exact stable M π χ (m.restrictedAssignment rπ d) i c a o hχ

end
end Endoscopy.CoTempered.RationalRealization
end Langlands
