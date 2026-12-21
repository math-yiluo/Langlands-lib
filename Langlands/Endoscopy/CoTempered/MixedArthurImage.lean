import Langlands.Endoscopy.CoTempered.MixedExistence
import Langlands.Endoscopy.CoTempered.MixedOperators

/-! # The ordinary GL image condition for a pair of Arthur rows -/

noncomputable section
namespace Langlands.Endoscopy
universe u t l
set_option maxHeartbeats 1400000

namespace TwistedAubert.GLComplex
open SmoothRep
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
    {X : GLComplex.{u,l} D n}

/-- An identification of the terminal quotient gives the ordinary image
with one of the two possible signs. -/
theorem ordinaryImage_of_last {B : GeneralLinear.BlockShape n} (hs : X.Supported B) :
    letI := D.topology
    ∀ (W : SmoothRep.{0,u,max u l} ℂ (GeneralLinear n E.Carrier))
      (hW : W.representation.IsIrreducible),
      (X.last (B.length - 1)).val.representation.Equiv W.representation →
      X.OrdinaryImage W hW := by
  let := D.topology
  intro W hW e
  have he := FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv
    (X.last (B.length - 1)).property (hasFiniteLength_of_isIrreducible hW) e
  have hc := (X.signed_class B hs).trans he
  rcases neg_one_pow_eq_or ℤ (n - B.length) with h | h
  · rw [h,one_smul] at hc
    exact Or.inl hc
  · rw [h,neg_smul,one_smul,neg_eq_iff_eq_neg] at hc
    exact Or.inr hc

/-- Detection against an irreducible target implies the ordinary identification. -/
theorem TerminalComparison.ordinaryImage :
    letI := D.topology
    X.A.representation.IsIrreducible →
    ∀ (W : SmoothRep.{0,u,max u l} ℂ (GeneralLinear n E.Carrier))
      (hW : W.representation.IsIrreducible) (A : W ≃ₗ[ℂ] W) (β : ℂ),
      X.TerminalComparison W.representation A β → X.OrdinaryImage W hW := by
  let := D.topology
  rintro hX W hW A β ⟨B,t,hs,v,hv,_⟩
  have ht : t ≠ 0 := by rintro rfl; exact hv rfl
  let := hW
  let := X.irreducible_last B hs hX
  exact ordinaryImage_of_last hs W hW
    (t.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero t).resolve_right ht))
end TwistedAubert.GLComplex

namespace CoTempered.MixedOperators.ArthurRow
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (src : ArthurRow.{u,t,l} σ hσ ψW c X)
    (tgt : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))

/-- Ordinary class comparison for the simultaneous exchange of the two
special linear factors. This condition uses only the representations. -/
def OrdinarySwap : Prop :=
  letI := (fieldData F E).topology
  let N := ∑ j, d j
  let x := GeneralLinear.finiteLengthClass N E.field src.rep src.finite
  let y := GeneralLinear.finiteLengthClass N E.field tgt.rep tgt.finite
  let z := Aubert.alternatingOperator.{u,l} (E.asPadicField (p := p)) (fieldData F E) N x
  z = y ∨ z = -y

/-- A nonzero terminal scalar for the specified Arthur actions exists
exactly when the ordinary image agrees with the swapped row up to sign. -/
theorem ordinarySwap_iff (hc : letI := (fieldData F E).topology; Continuous σ) :
    src.OrdinarySwap tgt ↔ ∃ β : ℂ, β ≠ 0 ∧ TerminalSign
      (sourceComplex σ hσ hc src.rep src.finite src.action src.twists) tgt.rep tgt.action β := by
  let := (fieldData F E).topology
  let Z := sourceComplex σ hσ hc src.rep src.finite src.action src.twists
  constructor
  · intro h
    exact Z.exists_terminalComparison src.pos src.irreducible tgt.rep tgt.irreducible h
      tgt.action tgt.twists
  · rintro ⟨β,_,h⟩
    exact TwistedAubert.GLComplex.TerminalComparison.ordinaryImage (X := Z) src.irreducible
      tgt.rep tgt.irreducible tgt.action β h

end CoTempered.MixedOperators.ArthurRow
end Langlands.Endoscopy
