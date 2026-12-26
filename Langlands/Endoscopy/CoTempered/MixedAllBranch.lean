import Langlands.Endoscopy.CoTempered.MixedAllFactors
import Langlands.Endoscopy.CoTempered.MixedChartedAmbient

/-! # The comparison and scalar inputs for the mixed ambient pair -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable PrincipalCuts
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open MixedComparisonKeys MixedKeyRows
open scoped Classical
universe u g r i o w t v k a l uc ul n
namespace MixedAllBranch
open MixedAmbientFamily MixedAllFactors

/-- Choose local scalars independently, retaining the two prescribed values. -/
theorem chooseScalars {I : Type*} [Zero I] (s₁ : I) (hne : s₁ ≠ 0)
    (P : I → ℂ → Prop) {a b : ℂ} (h₀ : P 0 a) (h₁ : P s₁ b)
    (h : ∀ s, s ≠ 0 → s ≠ s₁ → ∃ c, P s c) :
    ∃ f : I → ℂ, (∀ s, P s (f s)) ∧ f 0 = a ∧ f s₁ = b := by
  have aux : ∀ s, ∃ c, P s c ∧ (s = 0 → c = a) ∧ (s = s₁ → c = b) := by
    intro s
    by_cases hs : s = 0
    · subst s
      exact ⟨a, h₀, fun _ => rfl, fun e => (hne e.symm).elim⟩
    by_cases he : s = s₁
    · subst s
      exact ⟨b, h₁, fun e => (hne e).elim, fun _ => rfl⟩
    obtain ⟨c,hc⟩ := h s hs he
    exact ⟨c,hc,fun e => (hs e).elim,fun e => (he e).elim⟩
  exact ⟨fun s => (aux s).choose, fun s => (aux s).choose_spec.1,
    (aux 0).choose_spec.2.1 rfl, (aux s₁).choose_spec.2.2 rfl⟩

/-- Statements used to compare both factors at every label. -/
structure Lemmas : Prop where
  allFactors : MixedAllFactorsStatement.{t,v,k,i,g,r,o,a,n,u,ul}
  compare : MixedComparisonStatement.{t,v,k,i,g,r,o,a}
  factor : MixedFactorComparisonStatement.{t,v,k,i,g,r,o,a}
  transport : TransportMatchingStatement.{t,v,k,i,g,r,o,a,u,ul}

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}

set_option maxHeartbeats 1800000 in
/-- Local hypotheses for the comparison. The only required co-tempered negative
row is the distinguished singleton. The two positive row families determine the
two positive scalars, and all other labels have independent local inputs. -/
structure Inputs (E : MixedGamma.Expansion c.X C X) (Jd : B.Duality)
    (move : A (B.P y).I ≃+ A (B.P x).I) where
  common : Conditions J Jd y x move
  R₀ : InfinitesimalData.{t,v,k,n} B.C
  /-- The Galois involution of `E` over `F`, trivial exactly in the split case. -/
  σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field
  hσ : σ * σ = 1
  continuous : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology; Continuous σ
  split : σ = 1 ↔ c.X.D.factors.lift = none
  ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E
  invariant : ∀ e, ψW (σ e) = ψW e
  cor : Correspondence.FullMap.{u,uc,max u ul}
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
  full : Correspondence.IsFullCorrespondence
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)) cor
  /-- The block of the negative side at the distinguished label of `x`. -/
  block : B.C.Block
  minus : (B.P x).minus (p.component p.flipAll) = {block}
  classes : R₀.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
  classes_dual : ∀ cl, (match c.X.D.factors.lift with
    | none => dualBasisEquiv (classes cl)
    | some q => q.conjugateDual (classes cl)) = classes (R₀.dual cl)
  classes_block : (R₀.classes block).map classes = infinitesimalClasses (aClassOf c.X.D.factors.gl)
  parity : ℂ
  oldParity : ∀ i, HasParity c.X.D.factors.action (c.blocks.block i).A.val parity
  glParity : HasParity c.X.D.factors.action c.X.D.factors.gl.val parity
  nonvanishing : MixedFactorSign.Nonvanishing J (J.choice x (move 0)).pos.key
  nonvanishing' : MixedFactorSign.Nonvanishing J
    (J.choice x (move (move.symm (p.component p.flipAll)))).pos.key
  Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)
  hatted : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y
  whole : PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} σ hσ continuous ψW cor J Jd Y.X
    (J.choice y 0).pos.key (J.choice x (move 0)).pos.key
  plus : let s₁ := move.symm (p.component p.flipAll)
    PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} σ hσ continuous ψW cor J Jd
      (fun j : Fin Y.m => Y.X j.castSucc) (J.choice y s₁).pos.key (J.choice x (move s₁)).pos.key
  principal : ∀ s, s = 0 ∨ s = move.symm (p.component p.flipAll) →
    J.ECR1 (J.choice y s).pos.key ∧ J.ECR1 (J.choice x (move s)).pos.key ∧
      ∀ t, ∃ f, (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f t
  zeroGroup : (J.choice y 0).neg.key.G = (J.choice x (move 0)).neg.key.G
  zeroDual : ∀ π, Jd.dual (B.P (J.choice y 0).neg.key).group π = π ∧ Jd.sign _ π = 1
  singleton : let s₁ := move.symm (p.component p.flipAll)
    J.Negative R₀ Jd y x s₁ (move s₁)
  otherPos : ∀ s, s ≠ 0 → s ≠ move.symm (p.component p.flipAll) →
    ∃ β, Input.{t,v,k,i,g,r,o,a,u,ul} J Jd (fieldData c.X.D.factors.F c.X.D.factors.E)
      (J.choice y s).pos.key (J.choice x (move s)).pos.key β
  otherNeg : ∀ s, s ≠ 0 → s ≠ move.symm (p.component p.flipAll) →
    ∃ γ, NegativeInput.{t,v,k,i,g,r,o,a,n,u,ul} J Jd (fieldData c.X.D.factors.F c.X.D.factors.E)
      R₀ y x s (move s) γ

set_option maxHeartbeats 1800000 in
/-- Assemble one comparison at all labels. Its scalar inputs work for all
realizations of the expansion of the same chain, including different models
of the mixed member. -/
def AllBranchStatement : Prop :=
  Lemmas.{u,g,r,i,o,t,v,k,a,ul,n} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}
    (E : MixedGamma.Expansion c.X C X)
    (Jd : B.Duality) (move : A (B.P y).I ≃+ A (B.P x).I),
    Inputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (p := p) (hρ := hρ) (hg := hg) E Jd move →
    ∃ T : MixedPairing.Comparison J y x, T.move = move ∧
      (∀ π, HEq (T.dual π) (Jd.dual _ π)) ∧ T.sign = Jd.sign _ ∧
      ∀ {X' : StarData.{u,g,r,i,o}} (E' : MixedGamma.Expansion c.X C X'),
        Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul}
          (p := p) (hρ := hρ) (hg := hg) E' T)

/-- A property determined by the component map and duality may be imposed together
with the two scalar inputs on the same comparison. -/
theorem Inputs.exists_factors_and
    (hB : AllBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n})
    (h : Lemmas.{u,g,r,i,o,t,v,k,a,ul,n})
    {E : MixedGamma.Expansion c.X C X} {Jd : B.Duality}
    {move : A (B.P y).I ≃+ A (B.P x).I}
    (I : Inputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (p := p) (hρ := hρ) (hg := hg)
      E Jd move) (Q : MixedPairing.Comparison J y x → Prop)
    (hQ : ∀ T : MixedPairing.Comparison J y x, T.move = move →
      (∀ π, HEq (T.dual π) (Jd.dual _ π)) → Q T) :
    ∃ T : MixedPairing.Comparison J y x,
      Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul}
        (p := p) (hρ := hρ) (hg := hg) E T) ∧ Q T := by
  obtain ⟨T, hm, hd, _, hF⟩ := hB h E Jd move I
  exact ⟨T, hF E, hQ T hm hd⟩

end MixedAllBranch
end Langlands.Endoscopy.CoTempered
