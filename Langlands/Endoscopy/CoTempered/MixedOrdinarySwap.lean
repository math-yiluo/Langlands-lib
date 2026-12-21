import Langlands.Endoscopy.CoTempered.MixedArthurImage

/-! # The ordinary Aubert image of a mixed Arthur row on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

/-- The Aubert involution of `GL_N(E)` exchanges, up to sign in the finite-length
Grothendieck group, the representation `π_ψ` attached to a mixed family `X` with the
representation `π_ψ̂` attached to the family with the two special linear factors
exchanged. The family has one block `X k = φ₀ ⊠ S₂` with `φ₀` irreducible tempered and
all other blocks tempered (the shape of AGIKMS Proposition 4.5.2), and `src`, `tgt` are
Arthur rows of `X` and of the swapped family for a full correspondence `c`. -/
def MixedOrdinarySwapStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n : ℕ} {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n),
    (∀ j, j ≠ k → TemperedA (X j)) → MixedOperators.Shape (X k) → (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1) (ψW : AdditiveCharacter F E)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X)
      (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j))),
      src.OrdinarySwap tgt

namespace MixedOperators.ArthurRow

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- Under `MixedOrdinarySwapStatement`, the actual Aubert complex of the source row has
a nonzero terminal sign on the swapped row. -/
theorem exists_terminalSign (h : MixedOrdinarySwapStatement.{u,t,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hc : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (hcont : letI := (fieldData F E).topology; Continuous σ)
    (src : ArthurRow.{u,t,l} σ hσ ψW c X)
    (tgt : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j))) :
    ∃ β : ℂ, β ≠ 0 ∧ TerminalSign
      (sourceComplex σ hσ hcont src.rep src.finite src.action src.twists)
      tgt.rep tgt.action β :=
  (src.ordinarySwap_iff tgt hcont).mp (h X k htemp hshape hd σ hσ ψW c hc src tgt)

end MixedOperators.ArthurRow
end Langlands.Endoscopy.CoTempered
