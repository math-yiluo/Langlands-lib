import Langlands.Endoscopy.CoTempered.MixedComparisonPair
import Langlands.Endoscopy.CoTempered.MixedKeyCharts

/-! # The ambient comparison of case (c) with its factor inputs from row pairs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable PrincipalCuts
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open MixedComparisonKeys MixedKeyRows
open scoped Classical
universe u g r i o w t v k a l uc ul n

namespace MixedBranchRows

/-- The Library statements from which the ambient comparison is assembled. -/
structure Lemmas : Prop where
  ambient : MixedAmbientComparisonStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,u,ul}
  assembly : MixedComparisonAssemblyStatement.{t,v,k,i,g,r,o,a,n}
  branch : MixedBranchFactorsStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}
  transport : TransportMatchingStatement.{t,v,k,i,g,r,o,a,u,ul}

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}

set_option maxHeartbeats 1600000 in
/-- The inputs of `MixedAmbientComparisonStatement` for the pair `(y, x)`, with the change
of the positive key at every `s` and the factor inputs at `0` and at
`s₁ = move.symm (p.component p.flipAll)` given by one family of row pairs `rows s`
(`MixedKeyRows.RowPair`). The key change at `s` has the sign `(rows s).β` of the row pair;
the families of the row pairs at `0` and at `s₁` have the total characters of every hatted
family and of every hatted family without its last member. -/
structure AmbientInputs (E : MixedGamma.Expansion c.X C X) where
  /-- The infinitesimal data of the negative factors. -/
  R₀ : InfinitesimalData.{t,v,k,n} B.C
  /-- The common Aubert duality. -/
  Jd : B.Duality
  onto : ∀ H, Function.Surjective (Jd.dual H)
  hG : (B.P x).group = (B.P y).group
  /-- The identification of the endoscopic labels of `y` and `x`. -/
  move : A (B.P y).I ≃+ A (B.P x).I
  det : ∀ s, (B.P x).family.det (move s) = (B.P y).family.det s
  sign_sq : ∀ π, Jd.sign (B.P y).group π ^ 2 = 1
  evenO : B.C.kind (B.P x).group = .evenO →
    B.S.ComponentTests (B.P x).group ∧
    ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
      Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
      (∀ π, irrEquiv Jd onto hG.symm (t.twist π) = t'.twist (irrEquiv Jd onto hG.symm π)) ∧
      ∀ π, Jd.sign _ (t.twist π) = Jd.sign _ π
  hp : ∀ s, (J.E x (move s)).split.pos.param.group = (J.E y s).split.pos.param.group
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
  /-- The number of members of the family of the row pair at `s`. -/
  size : A (B.P y).I → ℕ
  dims : ∀ s, Fin (size s) → ℕ
  /-- The family of A-parameters of the Weil group of `E` of the row pair at `s`. -/
  family : ∀ s j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dims s j)
  /-- The row pair from the positive key of `y` at `s` to that of `x` at `move s`. -/
  rows : ∀ s, RowPair.{u,uc,ul} σ hσ continuous ψW cor (family s) J
    (J.choice y s).pos.key (J.choice x (move s)).pos.key
  /-- The change of the positive key at `s`, with the sign of the row pair. -/
  keys : ∀ s, KeyChange.{g,r,i,o,t,v,k,a,u,ul} J (fieldData c.X.D.factors.F c.X.D.factors.E)
    (J.choice y s).pos.key (J.choice x (move s)).pos.key (rows s).β
  pos_sign_sq : ∀ s π, Jd.sign (J.E y s).split.pos.param.group π ^ 2 = 1
  beta_sq : ∀ s, (rows s).β ^ 2 = 1
  ecr1 : ∀ s, J.ECR1 (J.choice y s).pos.key
  ecr1' : ∀ s, J.ECR1 (J.choice x (move s)).pos.key
  principal : ∀ s, J.PrincipalAubert (J.choice y s).pos.key Jd
    (J.L (J.choice y s).pos.key).extendedTheta (keys s).twisted
  matching : ∀ s (t : B.S.ConnectedTest (J.choice x (move s)).pos.factor.param.group), ∃ f,
    (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f
      ((J.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))
  virtual_pos : ∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).pos.key).group),
    Jd.virtual (B.P (J.choice y s).pos.key) 0 π f.val =
      Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val
  /-- The co-tempered negative factors. -/
  neg : ∀ s, J.Negative R₀ Jd y x s (move s)
  virtual_neg : ∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).neg.key).group),
    Jd.virtual (B.P (J.choice y s).neg.key) 0 π f.val =
      Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val
  decompose : ∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
    ∃ (m : ℕ) (t : Fin m → B.S.Test (B.P x).group) (h : Fin m → (J.E x (move s)).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
      ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (J.E x (move s)).Matches (t j) (h j)
  transport : ∀ s (f : B.S.Test (B.P x).group) (h : (J.E x (move s)).Tests),
    B.S.Support (B.P x) (move s) f → (J.E x (move s)).Matches f h →
      B.S.Support (B.P y) s (hG ▸ f) ∧
      ∃ h' : (J.E y s).Tests, (J.E y s).Matches (hG ▸ f) h' ∧ HEq h'.1 h.1 ∧ HEq h'.2 h.2
  endoscopic : ∀ s, J.EndoscopicAubert y Jd s
  ecr2 : J.ECR2 y
  virtual : ∀ s π f, B.S.Support (B.P y) s f →
    Jd.virtual (B.P y) s π f = Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f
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
  /-- The family of the row pair at `0` has the total character of every hatted family. -/
  whole : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y → SameTrace (family 0) Y.X
  /-- The family of the row pair at `s₁` has the total character of every hatted family
  without its last member. -/
  plus : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    SameTrace (family (move.symm (p.component p.flipAll))) (fun i : Fin Y.m => Y.X i.castSucc)

namespace AmbientInputs
variable {E : MixedGamma.Expansion c.X C X}
  (I : AmbientInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (y := y) (p := p) (hρ := hρ) (hg := hg) E)

set_option maxHeartbeats 1600000 in
/-- `MixedAmbientComparisonStatement` applied to the inputs: there is a comparison with
identification `I.move`, duality `I.Jd.dual` and negative factors `(I.neg s).factor`
carrying the factor inputs `MixedBranch.Factors`. -/
theorem exists_comparison (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) :
    ∃ T : MixedPairing.Comparison J y x, T.move = I.move ∧
      (∀ π, HEq (T.dual π) (I.Jd.dual _ π)) ∧ (∀ s, HEq (T.neg s) (I.neg s).factor) ∧
      Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ)
        (hg := hg) E T) :=
  h.ambient h.assembly h.branch h.transport E I.R₀ I.Jd I.onto I.hG I.move I.det I.sign_sq
    I.evenO I.hp (fun s => (I.rows s).β) (fieldData c.X.D.factors.F c.X.D.factors.E) I.keys
    I.pos_sign_sq I.beta_sq I.ecr1 I.ecr1' I.principal I.matching I.virtual_pos I.neg
    I.virtual_neg I.decompose I.transport I.endoscopic I.ecr2 I.virtual I.block I.minus
    I.classes I.classes_dual I.classes_block I.parity I.oldParity I.glParity I.σ I.hσ
    I.continuous I.split I.ψW I.invariant I.cor I.full
    (fun F₀ _ _ hβ Y hY =>
      ((I.rows 0).reindex (I.whole Y hY)).factorInput F₀ hβ (I.ecr1' 0) I.nonvanishing)
    (fun F₀ _ _ hβ Y hY =>
      ((I.rows _).reindex (I.plus Y hY)).factorInput F₀ hβ (I.ecr1' _) I.nonvanishing')

/-- The comparison of the inputs: a comparison given by `exists_comparison`. Its
identification, duality and negative factors are those of the inputs
(`comparison_move`, `comparison_dual`, `comparison_neg`). -/
def comparison (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) : MixedPairing.Comparison J y x :=
  Classical.choose (I.exists_comparison h)

theorem comparison_move (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) :
    (I.comparison h).move = I.move :=
  (Classical.choose_spec (I.exists_comparison h)).1

theorem comparison_dual (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) :
    ∀ π, HEq ((I.comparison h).dual π) (I.Jd.dual _ π) :=
  (Classical.choose_spec (I.exists_comparison h)).2.1

theorem comparison_neg (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) :
    ∀ s, HEq ((I.comparison h).neg s) (I.neg s).factor :=
  (Classical.choose_spec (I.exists_comparison h)).2.2.1

theorem factors (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}) :
    Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ)
      (hg := hg) E (I.comparison h)) :=
  (Classical.choose_spec (I.exists_comparison h)).2.2.2

/-- A property of comparisons that holds for every comparison with the identification and
the duality of the inputs holds, together with the factor inputs, for some comparison. -/
theorem exists_factors_and (h : Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n})
    (Q : MixedPairing.Comparison J y x → Prop)
    (hQ : ∀ T : MixedPairing.Comparison J y x, T.move = I.move →
      (∀ π, HEq (T.dual π) (I.Jd.dual _ π)) → Q T) :
    ∃ T : MixedPairing.Comparison J y x,
      Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ)
        (hg := hg) E T) ∧ Q T :=
  ⟨I.comparison h, I.factors h, hQ _ (I.comparison_move h) (I.comparison_dual h)⟩

end AmbientInputs

end MixedBranchRows

end Langlands.Endoscopy.CoTempered
