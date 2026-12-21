import Langlands.Endoscopy.CoTempered.MixedSplitInput
import Langlands.Endoscopy.CoTempered.MixedOrdinarySwap

/-! # Factor inputs of the mixed split from the ordinary Aubert image -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement

universe u uc l t v w i g r o a

namespace MixedSplitInput.FactorInput

section OrdinaryBeta

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- The terminal sign supplied by `MixedOrdinarySwapStatement`: a nonzero scalar by which
the terminal map of the actual Aubert complex of the source row detects the twisted action
of the swapped row. It is chosen from `MixedOperators.ArthurRow.exists_terminalSign`. -/
def ordinaryBeta (h : MixedOrdinarySwapStatement.{u,uc,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j))) : ℂ :=
  (MixedOperators.ArthurRow.exists_terminalSign h k htemp hshape hd hfull hc src tgt).choose

/-- The sign `ordinaryBeta` is nonzero. -/
theorem ordinaryBeta_ne_zero (h : MixedOrdinarySwapStatement.{u,uc,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j))) :
    ordinaryBeta h k htemp hshape hd hfull hc src tgt ≠ 0 :=
  (MixedOperators.ArthurRow.exists_terminalSign h k htemp hshape hd hfull hc src
    tgt).choose_spec.1

/-- The sign `ordinaryBeta` is a terminal sign of the actual Aubert complex of the source
row on the swapped row. -/
theorem ordinaryBeta_terminal (h : MixedOrdinarySwapStatement.{u,uc,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j))) :
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action (ordinaryBeta h k htemp hshape hd hfull hc src tgt) :=
  (MixedOperators.ArthurRow.exists_terminalSign h k htemp hshape hd hfull hc src
    tgt).choose_spec.2

end OrdinaryBeta

/-- A factor input whose terminal sign comes from `MixedOrdinarySwapStatement`: for a
family `X` of the shape of AGIKMS Proposition 4.5.2 and a full correspondence `c`, the
rows, their identification with the key rows, the signed identity, ECR1 and the
nonvanishing at the target key give a `FactorInput`. Its sign `β` is by definition
`ordinaryBeta`, which is nonzero by `ordinaryBeta_ne_zero`. -/
def ofOrdinary (h : MixedOrdinarySwapStatement.{u,uc,l})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (k : Fin n) (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
    {a b : Key K} {P Q : ECR.Parameter.{t,v,w,i} B.C} {ea : B.P a = P} {eb : B.P b = Q}
    {F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)}
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j)))
    (degree : ∑ j, d j = b.G.degree)
    (srcRow : MixedOperators.Row σ hσ src.rep src.action (D.gl a))
    (tgtRow : MixedOperators.Row σ hσ tgt.rep tgt.action (D.gl b))
    (signed : ∀ shape supported, MixedFactorSign.SignedIdentity D ea eb F₀
      (MixedFactorSign.transport hc degree src.rep src.finite src.action src.twists shape
        supported srcRow tgtRow).cuts)
    (ecr1 : D.ECR1 b) (nonvanishing : MixedFactorSign.Nonvanishing D b) :
    FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀ where
  src := src
  tgt := tgt
  degree := degree
  srcRow := srcRow
  tgtRow := tgtRow
  β := ordinaryBeta h k htemp hshape hd hfull hc src tgt
  terminal := ordinaryBeta_terminal h k htemp hshape hd hfull hc src tgt
  signed := signed
  ecr1 := ecr1
  nonvanishing := nonvanishing

end MixedSplitInput.FactorInput
end Langlands.Endoscopy.CoTempered
