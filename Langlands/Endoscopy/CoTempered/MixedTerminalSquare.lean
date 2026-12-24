import Langlands.Endoscopy.CoTempered.MixedAmbientFamily

/-! # The square of a terminal sign between Arthur rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open MixedKeyRows
open scoped Classical
universe u g r i o w t v k a l uc ul n
set_option maxHeartbeats 1800000

/-- The terminal sign between two Arthur rows squares to one (AGIKMS §4.1: the sign `β(ψ)`
defined after Proposition 4.1.1 lies in `{±1}`). Let `src` and `tgt` be Arthur rows
on `GL_N(E)`: irreducible representations with operators in Arthur's normalization for the
pinned twist `σ`. If the actual Aubert complex of `src` has the terminal sign `β` on `tgt`
(`MixedOperators.TerminalSign`), then `β ^ 2 = 1`. -/
def TerminalSquareStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    (hc : letI := (fieldData F E).topology; Continuous σ) {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {m : ℕ} {d : Fin m → ℕ} {X X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X') {β : ℂ},
    MixedOperators.TerminalSign
        (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
        tgt.rep tgt.action β →
      β ^ 2 = 1

section Pairs
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
  {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {m : ℕ} {d : Fin m → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

/-- The sign of a row pair squares to one. -/
theorem MixedKeyRows.RowPair.β_sq (hS : TerminalSquareStatement.{u,l,uc}) {x y : Key K}
    (P : RowPair.{u,uc,l} σ hσ hc ψW c X D x y) : P.β ^ 2 = 1 :=
  @hS p _ F E σ hσ hc ψW c m d X _ P.src P.tgt P.β P.terminal

/-- The sign of a GL input of a factor comparison squares to one. -/
theorem MixedSplitInput.FactorInput.β_sq (hS : TerminalSquareStatement.{u,l,uc})
    {a b : Key K} {P Q : ECR.Parameter.{t,v,k,i} B.C} {ea : B.P a = P} {eb : B.P b = Q}
    {F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)}
    (I : MixedSplitInput.FactorInput σ hσ hc ψW c X D ea eb F₀) : I.β ^ 2 = 1 :=
  @hS p _ F E σ hσ hc ψW c m d X _ I.src I.tgt I.β I.terminal

end Pairs

namespace MixedAmbientFamily

section Inputs
open PacketTable MixedComparisonKeys

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {x y : Key K} {p : B.Presentation x}

namespace LocalInputs

variable (L : LocalInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (c := c) (y := y) (p := p))

omit [DecidableEq W] in
/-- Key data at `s` for a row pair `P` from a key change with the sign `P.β` and the
principal Aubert identity for it: the condition `P.β ^ 2 = 1` follows from
`TerminalSquareStatement`. -/
theorem keyData_of (hS : TerminalSquareStatement.{u,ul,uc}) (s : A (B.P y).I) {m : ℕ}
    {d : Fin m → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j)}
    (P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key)
    (Kc : KeyChange.{g,r,i,o,t,v,k,a,u,ul} J (fieldData c.X.D.factors.F c.X.D.factors.E)
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key P.β)
    (hpr : J.PrincipalAubert (J.choice y s).pos.key L.Jd
      (J.L (J.choice y s).pos.key).extendedTheta Kc.twisted) :
    L.KeyData s P :=
  ⟨Kc, RowPair.β_sq hS P, hpr⟩

end LocalInputs

end Inputs

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
