import Langlands.Endoscopy.CoTempered.InitialComponentExchange

/-! # Cancellation and outer tests for rank-one movement -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted HarmonicAnalysis
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup

universe i g r

namespace InitialComponent
variable {L : LocalGroup.{g}}

private theorem identify (M : L.AubertModels.{g,r}) (π τ : L.Irr.{g,r})
    (e : Nonempty ((M.sharp π).representation.Equiv (L.model τ).representation)) :
    M.dual π = τ := by
  apply Subtype.ext
  exact ((irreducibleIsoClass_eq_iff_nonempty_equiv (M.irreducible π)
    τ.val.exists_eq.choose_spec.choose).mpr e).trans τ.val.exists_eq.choose_spec.choose_spec

private theorem cancel (M : L.AubertModels.{g,r}) (π τ : L.Irr.{g,r})
    (X Y T : SmoothRep.{0,g,r} ℂ L.X) (len₀ : X.HasFiniteLength) (len₁ : Y.HasFiniteLength)
    (zero : ofRepresentation X len₀ = ofRepresentation (L.model π)
      (hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose))
    (one : ofRepresentation Y len₁ = ofRepresentation (L.model π)
      (hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose) +
      ofRepresentation (L.model τ) (hasFiniteLength_of_isIrreducible τ.val.exists_eq.choose_spec.choose))
    (terminal : Nonempty (T.representation.Equiv (M.sharp π).representation))
    (f : X.representation.IntertwiningMap Y.representation)
    (proj : ∃ q : Y.representation.IntertwiningMap T.representation,
      IsShortExact (A := X) (B := Y) (C := T) f q) : M.dual π = τ := by
  obtain ⟨q, hs⟩ := proj
  obtain ⟨e⟩ := terminal
  have ht : T.HasFiniteLength := hasFiniteLength_of_isIrreducible
    (SmoothRep.isIrreducible_of_equiv (A := M.sharp π) (B := T) e.symm (M.irreducible π))
  have eq := ofRepresentation_shortExact len₀ len₁ ht hs
  rw [one, zero] at eq
  obtain ⟨d⟩ := (ofRepresentation_eq_irreducible_iff T (L.model τ) ht
    τ.val.exists_eq.choose_spec.choose
    (hasFiniteLength_of_isIrreducible τ.val.exists_eq.choose_spec.choose)).mp
      (add_left_cancel eq.symm)
  exact identify M π τ ⟨e.symm.trans d⟩

private theorem projection {D : IndexTwo L.identity.toSubgroup}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    (π : L.Irr.{g,max i g r}) (hinj : Function.Injective (first.{i,g,r} C π)) :
    ∃ q : (term.{i,g,r} C π 1).representation.IntertwiningMap
      (C.fullObj.{i,g,max i r} 1 (L.model π)).representation,
      IsShortExact (A := term.{i,g,r} C π 0) (B := term.{i,g,r} C π 1)
        (C := C.fullObj.{i,g,max i r} 1 (L.model π)) (first.{i,g,r} C π) q := by
  let A := SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)
  let T := C.fullObj.{i,g,max i r} 1 (L.model π)
  let q : (term.{i,g,r} C π 1).representation.IntertwiningMap T.representation :=
    terminalProjectionExtension.{i,g,max i r} D C.dec C.closed C.unimod C.anti C.mono
      C.action C.conj C.square A ((L.model π).representation D.ε) (C.component.{i,g,max i r} (L.model π))
      (D.epsilon_epsilon (L.model π).representation) 1
  refine ⟨q, hinj, ?_, ?_⟩
  · exact Aubert.General.Complex.terminalProjection_surjective.{i,g,max i r}
        C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A 1
  · exact (Aubert.General.Complex.terminalProjection_ker.{i,g,max i r}
        C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A 1).symm

private theorem quotient {D : IndexTwo L.identity.toSubgroup}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    (M : L.AubertModels.{g,max i g r}) (π τ : L.Irr.{g,max i g r})
    (h : OneStep.{i,g,r} C π M τ) : M.dual π = τ := by
  exact cancel.{g,max i g r} M π τ (term.{i,g,r} C π 0) (term.{i,g,r} C π 1) (C.fullObj.{i,g,max i r} 1 (L.model π))
    h.len₀ h.len₁ h.zero h.one h.terminal (first.{i,g,r} C π) (projection.{i,g,r} C π h.injective)

private theorem plane (D : IndexTwo L.identity.toSubgroup)
    (M : L.AubertModels.{g,r}) (π τ : L.Irr.{g,r}) (h : Plane L M π τ) : M.dual π ≠ π := by
  intro fix
  obtain ⟨P, hP⟩ := h.overlap
  have i : (L.model π).IsIrreducible := π.val.exists_eq.choose_spec.choose
  have j : (L.model τ).IsIrreducible := τ.val.exists_eq.choose_spec.choose
  have different : ¬Nonempty ((L.model τ).representation.Equiv (L.model π).representation) := by
    intro e
    apply h.distinct
    symm
    apply Subtype.ext
    exact τ.val.exists_eq.choose_spec.choose_spec.symm.trans
      (((irreducibleIsoClass_eq_iff_nonempty_equiv j i).mpr e).trans
        π.val.exists_eq.choose_spec.choose_spec)
  obtain ⟨e⟩ := (D.equiv_or_equiv_twist (L.model τ).representation
    (L.model π).representation j i P hP).resolve_left different
  have a := (isAdmissible_twist_iff D.character (L.model π).representation
    (D.open_character L.identity.isOpen)).mpr π.property
  apply different
  apply (ComponentAssignment.equiv_iff_outer D τ.property π.property j i P hP).mpr
  intro f hf
  have eq := (h.computes f).2 hf
  rw [h.raw f hf, h.rank, pow_one, neg_one_mul, ← M.theta_dual, fix] at eq
  rw [Character.distribution_eq_of_equiv L.haar τ.property a e,
    ComponentAssignment.outer_twist D D.character (le_of_eq D.character_ker.symm) π.property a f hf,
    D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_mul]
  exact eq.symm

end InitialComponent

theorem initialComponentExchange : InitialComponentExchangeStatement.{i,g,r} :=
  ⟨@InitialComponent.quotient.{i,g,r}, @InitialComponent.plane.{g,r}⟩

end Langlands.Endoscopy.CoTempered
