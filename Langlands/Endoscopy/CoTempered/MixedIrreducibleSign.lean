import Langlands.Endoscopy.CoTempered.MixedHatTrace
import Langlands.Endoscopy.CoTempered.MixedSignedStatement
import Langlands.Endoscopy.CoTempered.MixedRows

/-! # The terminal sign of the single mixed block on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

/-- AGIKMS Proposition 4.5.1 on `GL_N(E)`, `N = ∑ j, d j`, for the irreducible parameter
`ψ₀ = φ₀ ⊠ S₂`. Let `X` be a family over `Fin 1` of A-parameters of common parity whose block
`X k` has the shape `MixedOperators.Shape (X k)`, with the pinned twist `σ` (trivial exactly when
`lift = none`), a `σ`-invariant additive character `ψW` and a full correspondence `c`. For every
Arthur row `src` of `X` (the representation `π_{ψ₀}` with Arthur's action) and every Arthur row
`tgt` of the swapped family (`π_{ψ̂₀}` with Arthur's action), the actual twisted Aubert complex
of `src` with the pinned twist has the terminal sign `MixedCross.sign lift X`, that is
`(-1)^{r(ψ₀)}`, on `(tgt.rep, tgt.action)`. -/
def MixedIrreducibleSignStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
    {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    MixedOperators.Shape (X k) → (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (src : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c X)
      (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j))),
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action (MixedCross.sign lift X)

/-- The twisted character identity on `Î_{ψ₀}` for the single mixed block follows from the
signed extension for the single mixed block, the existence of representations with Arthur's
action, and the terminal sign of the single mixed block. -/
def MixedHatTraceReductionStatement : Prop :=
  MixedSignedSingleStatement.{u,t,l} → ArthurRowStatement.{u,t,l} →
    MixedIrreducibleSignStatement.{u,t,l} → MixedHatTraceStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
