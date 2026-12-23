import Langlands.Endoscopy.CoTempered.MixedComparisonPair
import Langlands.Endoscopy.CoTempered.MixedSplitDetected

/-! # Key changes from the actual Aubert complex of a GL row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable
open scoped Classical
universe u uc l t v k i g r o a uF uV ga ga' gb gb'

namespace MixedComparisonKeys

section Terminal
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- The change of GL coordinates read through two GL rows: from the GL group of the
key of `tgt` to the GL group of the key of `src`, through `GL_N(E)`. -/
def rowChange {a b : Key K} {N : ℕ} {U U' : MixedSign.Space.{uF,uV} F E N}
    {op : U ≃ₗ[ℂ] U} {op' : U' ≃ₗ[ℂ] U'}
    (src : MixedOperators.Row σ hσ U op (D.gl a))
    (tgt : MixedOperators.Row σ hσ U' op' (D.gl b)) :
    (D.gl b).glGroup.X ≃ₜ* (D.gl a).glGroup.X :=
  letI := (fieldData F E).topology
  tgt.group.symm.trans src.group

/-- The inverse change of coordinates of two GL rows intertwines the twists. -/
theorem rowChange_symm_twist {a b : Key K} {N : ℕ} {U U' : MixedSign.Space.{uF,uV} F E N}
    {op : U ≃ₗ[ℂ] U} {op' : U' ≃ₗ[ℂ] U'}
    (src : MixedOperators.Row σ hσ U op (D.gl a))
    (tgt : MixedOperators.Row σ hσ U' op' (D.gl b)) (z : (D.gl a).glGroup.X) :
    (rowChange src tgt).symm ((D.gl a).twist z) =
      (D.gl b).twist ((rowChange src tgt).symm z) := by
  let := (fieldData F E).topology
  obtain ⟨w, rfl⟩ := src.group.surjective z
  change tgt.group (src.group.symm ((D.gl a).twist (src.group w))) =
    (D.gl b).twist (tgt.group (src.group.symm (src.group w)))
  rw [← src.twist, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply,
    tgt.twist]

/-- The coordinate change of the transport of `MixedFactorSign.transport` is the
coordinate change of its two rows. -/
theorem transport_changeGL (hc : letI := (fieldData F E).topology; Continuous σ)
    {a b : Key K} {N : ℕ} (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (shape : GeneralLinear.BlockShape N)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {U : MixedSign.Space.{uF, max uF uV} F E N} {op : U ≃ₗ[ℂ] U}
    (tgt : MixedOperators.Row σ hσ U op (D.gl b)) :
    (MixedFactorSign.transport hc hN rep finite action twists shape supported src tgt).changeGL =
      rowChange src tgt := by
  subst hN
  rfl

/-- A row change along a coordinate change only depends on the coordinate change. -/
theorem change_of_eq {A : LocalGroup.{ga}} {A' : LocalGroup.{ga'}} {Bg : LocalGroup.{gb}}
    {Bg' : LocalGroup.{gb'}} {θ : MulAut A.X}
    {τ : MulAut A'.X} {e e' : A.X ≃ₜ* A'.X} (h : e = e') {he : ∀ x, e (θ x) = τ (e x)}
    {he' : ∀ x, e' (θ x) = τ (e' x)} {j : Bg.X ≃ₜ* Bg'.X} {R : PrincipalCuts.Row A Bg θ}
    {S : PrincipalCuts.Row A' Bg' τ}
    (c : R.Change e he j S) : Nonempty (R.Change e' he' j S) := by
  subst h
  exact ⟨c⟩

variable (D)

/-- The key change built from the actual Aubert complex of `(rep, action)` with the
pinned twist `σ`: the GL transport of `MixedFactorSign.transport` through the row `src`
of `(rep, action)` at `a` and the row `tgt` of `(U, op)` at `b`, with a supporting shape
of the terminal sign `β`. Its cut distribution is `β` times the twisted character at `b`
by `MixedFactorSign.cuts_eq_of_terminal`. The principal rows, their change and the Haar
compatibility are stated for the coordinate change `rowChange src tgt` of the two rows. -/
def KeyChange.ofTerminal (hc : letI := (fieldData F E).topology; Continuous σ)
    {a b : Key K} {N : ℕ} (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {U : MixedSign.Space.{uF, max uF uV} F E N} {op : U ≃ₗ[ℂ] U}
    (tgt : MixedOperators.Row σ hσ U op (D.gl b)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) U op β)
    (hg : (B.P a).group = (B.P b).group) (rows : D.PrincipalRows a) (rows' : D.PrincipalRows b)
    (presents : D.PresentsRows a rows) (presents' : D.PresentsRows b rows')
    (change : ∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change (rowChange src tgt).symm (rowChange_symm_twist src tgt)
        (connectedMap (B := B) hg) S))
    (haar : (D.gl b).glGroup.haar.map (rowChange src tgt) = (D.gl a).glGroup.haar) :
    KeyChange.{g,r,i,o,t,v,k,a,uF,uV} D (fieldData F E) a b β where
  Y := MixedFactorSign.transport hc hN rep finite action twists hT.choose
    hT.choose_spec.choose_spec.1 src tgt
  hg := hg
  rows := rows
  rows' := rows'
  presents := presents
  presents' := presents'
  change := by
    intro S hS
    obtain ⟨R, hR, ⟨c⟩⟩ := change S hS
    exact ⟨R, hR, change_of_eq (congrArg ContinuousMulEquiv.symm
      (transport_changeGL hc hN rep finite action twists _ _ src tgt).symm) c⟩
  haar := by
    unfold GLTransport.SameHaar
    rw [transport_changeGL]
    exact haar
  terminal := MixedFactorSign.cuts_eq_of_terminal hc hN rep finite action twists src tgt hT _ _

variable {D}

/-- The coordinate change of `KeyChange.ofTerminal` is that of its two rows. -/
theorem KeyChange.ofTerminal_changeGL (hc : letI := (fieldData F E).topology; Continuous σ)
    {a b : Key K} {N : ℕ} (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {U : MixedSign.Space.{uF, max uF uV} F E N} {op : U ≃ₗ[ℂ] U}
    (tgt : MixedOperators.Row σ hσ U op (D.gl b)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) U op β)
    (hg : (B.P a).group = (B.P b).group) (rows : D.PrincipalRows a) (rows' : D.PrincipalRows b)
    (presents : D.PresentsRows a rows) (presents' : D.PresentsRows b rows')
    (change : ∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change (rowChange src tgt).symm (rowChange_symm_twist src tgt)
        (connectedMap (B := B) hg) S))
    (haar : (D.gl b).glGroup.haar.map (rowChange src tgt) = (D.gl a).glGroup.haar) :
    (KeyChange.ofTerminal D hc hN rep finite action twists src tgt hT hg rows rows' presents
      presents' change haar).Y.changeGL = rowChange src tgt :=
  transport_changeGL hc hN rep finite action twists _ _ src tgt

end Terminal

section General
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uF} ℓ} {H : Q.TopologicalData}

/-- The twisted distribution of a key change is `β` times the twisted character at the
target key of the pulled-back test function. -/
theorem KeyChange.twisted_eq {a b : Key K} {β : ℂ}
    (X : KeyChange.{g,r,i,o,t,v,k,a,uF,uV} D H a b β)
    (f : HarmonicAnalysis.SchwartzBruhat (D.gl a).glGroup.X) :
    X.twisted f =
      β * (D.L b).extendedTheta (Hecke.TestFunction.pullback X.Y.changeGL.toHomeomorph f) :=
  X.terminal _

end General

section Ordinary
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
  {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- The key change whose terminal sign is `ordinaryBeta` of `MixedOrdinarySwapStatement`:
the source is the Arthur row `src` of the family `X` read at `a`, the target the Arthur
row `tgt` of the swapped family read at `b`. -/
def KeyChange.ofOrdinary (h : MixedOrdinarySwapStatement.{u,uc,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (hc : letI := (fieldData F E).topology; Continuous σ) {a b : Key K}
    (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j)))
    (degree : ∑ j, d j = b.G.degree)
    (srcRow : MixedOperators.Row σ hσ src.rep src.action (D.gl a))
    (tgtRow : MixedOperators.Row σ hσ tgt.rep tgt.action (D.gl b))
    (hg : (B.P a).group = (B.P b).group) (rows : D.PrincipalRows a) (rows' : D.PrincipalRows b)
    (presents : D.PresentsRows a rows) (presents' : D.PresentsRows b rows')
    (change : ∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change (rowChange srcRow tgtRow).symm (rowChange_symm_twist srcRow tgtRow)
        (connectedMap (B := B) hg) S))
    (haar : (D.gl b).glGroup.haar.map (rowChange srcRow tgtRow) = (D.gl a).glGroup.haar) :
    KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b
      (MixedSplitInput.FactorInput.ordinaryBeta h k htemp hshape hd hfull hc src tgt) :=
  KeyChange.ofTerminal D hc degree src.rep src.finite src.action src.twists srcRow tgtRow
    (MixedSplitInput.FactorInput.ordinaryBeta_terminal h k htemp hshape hd hfull hc src tgt)
    hg rows rows' presents presents' change haar

/-- The key change of the rows and terminal sign of a factor input. -/
def KeyChange.ofFactorInput {hc : letI := (fieldData F E).topology; Continuous σ}
    {a b : Key K} {P Q : ECR.Parameter.{t,v,k,i} B.C} {ea : B.P a = P} {eb : B.P b = Q}
    {F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)}
    (I : MixedSplitInput.FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀)
    (hg : (B.P a).group = (B.P b).group) (rows : D.PrincipalRows a) (rows' : D.PrincipalRows b)
    (presents : D.PresentsRows a rows) (presents' : D.PresentsRows b rows')
    (change : ∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change (rowChange I.srcRow I.tgtRow).symm
        (rowChange_symm_twist I.srcRow I.tgtRow) (connectedMap (B := B) hg) S))
    (haar : (D.gl b).glGroup.haar.map (rowChange I.srcRow I.tgtRow) = (D.gl a).glGroup.haar) :
    KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b I.β :=
  KeyChange.ofTerminal D hc I.degree I.src.rep I.src.finite I.src.action I.src.twists I.srcRow
    I.tgtRow I.terminal hg rows rows' presents presents' change haar

end Ordinary

end MixedComparisonKeys

open MixedComparisonKeys

/-- AGIKMS Lemma 4.4.4 (1), scalar part, for a key change `X` from `a` to `b` with
sign `β`: if ECR1 holds at `b` and some principal matching pair at `b` has nonzero
packet sum, a factor comparison `F₀` from the packet of `a` to the packet of `b`
satisfies the signed Aubert identity on the cut distribution of `X` exactly when its
scalar is `β`. -/
def KeyChangeScalarStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uF} ℓ} {H : Q.TopologicalData}
    {a b : Key K} {P P' : ECR.Parameter.{t,v,k,i} B.C} (ea : B.P a = P) (eb : B.P b = P')
    {β : ℂ} (X : KeyChange.{g,r,i,o,t,v,k,a,uF,uV} D H a b β)
    (F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)),
    D.ECR1 b → MixedFactorSign.Nonvanishing D b →
      (MixedFactorSign.SignedIdentity D ea eb F₀ X.Y.cuts ↔ F₀.beta = β)

end Langlands.Endoscopy.CoTempered
