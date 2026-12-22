import Langlands.Endoscopy.CoTempered.MixedSplitOrdinary

/-! # Positive factor inputs from a prescribed terminal sign -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement
open PacketTable Langlands.HarmonicAnalysis
open scoped Classical
universe u uc l t v w i g r o a uF uV

namespace MixedFactorSign
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {a b : Key K} {P Q : ECR.Parameter.{u,v,w,i} B.C} {ea : B.P a = P} {eb : B.P b = Q}
  {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- The cut distribution only uses the complex and the output coordinates. -/
theorem cuts_congr {q : ℕ} [Fact q.Prime] {E' : PadicField.{uF} q}
    {H : E'.TopologicalData} (X Y : GLTransport.{u,v,w,i,g,r,o,a,uF,uV} D a b H)
    (hx : X.X = Y.X) (ht : X.target = Y.target) : X.cuts = Y.cuts := by
  cases X
  cases Y
  dsimp only at hx ht
  subst_vars
  unfold GLTransport.cuts
  dsimp only

/-- The cut sum uses the complex and the target coordinates. It does not use
which supporting shape was used to read off the terminal sign. -/
theorem cuts_eq_of_terminal (hc : letI := (fieldData F E).topology; Continuous σ) {N : ℕ}
    (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E N} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl b)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) V op β)
    (shape : GeneralLinear.BlockShape N)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported shape)
    (f : SchwartzBruhat (D.gl b).glGroup.X) :
    (transport hc hN rep finite action twists shape supported src tgt).cuts f =
      β * (D.L b).extendedTheta f := by
  subst hN
  obtain ⟨s, hs, hd⟩ := detects hc rfl rep finite action twists src tgt hT
  have he := cuts_congr (transport hc rfl rep finite action twists shape supported src tgt)
    (transport hc rfl rep finite action twists s hs src tgt) rfl rfl
  exact (congrFun he f).trans ((transport hc rfl rep finite action twists s hs src tgt).signed hd f)

/-- The scalar equality in the factor comparison implies the signed identity
on every supported shape, without a nonvanishing hypothesis. -/
theorem signed_of_beta_eq (hc : letI := (fieldData F E).topology; Continuous σ) {N : ℕ}
    (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E N} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl b)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) V op β)
    (F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b))
    (hβ : F₀.beta = β) (h1 : D.ECR1 b) :
    ∀ shape supported, SignedIdentity D ea eb F₀
      (transport hc hN rep finite action twists shape supported src tgt).cuts := by
  subst ea eb
  intro shape supported f t hm
  refine (cuts_eq_of_terminal hc hN rep finite action twists src tgt hT shape supported f).trans ?_
  exact (congrArg (β * ·) (h1 f t hm)).trans (by rw [← hβ]; exact (F₀.compare t).symm)

end MixedFactorSign

namespace MixedSplitInput.FactorInput

/-- An ordinary swap and the prescribed scalar at the positive branch supply
all signed cut comparisons needed in the mixed split. -/
def ofOrdinaryBeta (h : MixedOrdinarySwapStatement.{u,uc,l})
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
    (hβ : F₀.beta = ordinaryBeta h k htemp hshape hd hfull hc src tgt)
    (ecr1 : D.ECR1 b) (nonvanishing : MixedFactorSign.Nonvanishing D b) :
    FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀ :=
  ofOrdinary h k htemp hshape hd hfull src tgt degree srcRow tgtRow
    (MixedFactorSign.signed_of_beta_eq hc degree src.rep src.finite src.action src.twists
      srcRow tgtRow (ordinaryBeta_terminal h k htemp hshape hd hfull hc src tgt) F₀ hβ ecr1)
    ecr1 nonvanishing

end MixedSplitInput.FactorInput
end Langlands.Endoscopy.CoTempered
