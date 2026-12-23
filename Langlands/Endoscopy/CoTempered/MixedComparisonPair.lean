import Langlands.Endoscopy.CoTempered.MixedBranchFactors
import Langlands.Endoscopy.CoTempered.TransportMatching

/-! # The inducing and the ambient comparison with a common Aubert duality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable PrincipalCuts
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n uE uX

namespace MixedComparisonKeys

section Dual
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (J : B.Duality)

/-- The Aubert duality `J.dual` as an equivalence between the irreducibles of
two equal groups, when it is surjective. -/
def irrEquiv (onto : ∀ H, Function.Surjective (J.dual H)) {G G' : B.C.G} (h : G = G') :
    B.S.Irr G ≃ B.S.Irr G' :=
  (Equiv.ofBijective (J.dual G) ⟨J.injective G, onto G⟩).trans
    (Equiv.cast (congrArg B.S.Irr h))

theorem irrEquiv_heq (onto : ∀ H, Function.Surjective (J.dual H)) {G G' : B.C.G}
    (h : G = G') (π : B.S.Irr G) : HEq (irrEquiv J onto h π) (J.dual G π) := by
  subst h
  rfl

end Dual

section Keys
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uE} ℓ} (H : Q.TopologicalData)

/-- Connected tests read at a key presenting the chosen factor are the same tests. -/
theorem atKey_heq {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M) {z : Key K}
    (e : d.key = z) (f : B.S.ConnectedTest d.factor.param.group) : HEq (d.atKey e f) f := by
  unfold Side.atKey
  exact eqRec_heq _ _

/-- The inverse coordinate change of a GL transport intertwines the twists. -/
theorem changeGL_symm_twist {y x : Key K} (Y : GLTransport.{t,v,k,i,g,r,o,a,uE,uX} D y x H)
    (z : (D.gl y).glGroup.X) :
    Y.changeGL.symm ((D.gl y).twist z) = (D.gl x).twist (Y.changeGL.symm z) := by
  apply Y.changeGL.injective
  rw [Y.changeGL_twist, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- A GL transport from the key `a` to the key `b` with the geometric data of
`TransportMatchingStatement` and the terminal sign `β`: the principal matching
relations at both keys are presented by rational orbital rows, every row at `b`
is the change of a row at `a`, the coordinate change preserves the Haar
measures, and the cut distribution of the transport is `β` times the twisted
character at `b`. -/
structure KeyChange (a b : Key K) (β : ℂ) where
  Y : GLTransport.{t,v,k,i,g,r,o,a,uE,uX} D a b H
  hg : (B.P a).group = (B.P b).group
  rows : D.PrincipalRows a
  rows' : D.PrincipalRows b
  presents : D.PresentsRows a rows
  presents' : D.PresentsRows b rows'
  change : ∀ S ∈ rows', ∃ R ∈ rows,
    Nonempty (R.Change Y.changeGL.symm (changeGL_symm_twist D H Y) (connectedMap (B := B) hg) S)
  haar : Y.SameHaar
  terminal : ∀ f, Y.cuts f = β * (D.L b).extendedTheta f

variable {D H}

/-- The twisted distribution at `a`: the cut distribution of the transport on
the test functions pulled back along the coordinate change. -/
def KeyChange.twisted {a b : Key K} {β : ℂ}
    (X : KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H a b β) : AubertFamily.Twisted D a :=
  fun (f : HarmonicAnalysis.SchwartzBruhat (D.gl a).glGroup.X) =>
    X.Y.cuts (Hecke.TestFunction.pullback X.Y.changeGL.toHomeomorph f)

theorem KeyChange.twisted_apply {a b : Key K} {β : ℂ}
    (X : KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H a b β)
    (f : HarmonicAnalysis.SchwartzBruhat (D.gl a).glGroup.X) :
    X.twisted f = X.Y.cuts (Hecke.TestFunction.pullback X.Y.changeGL.toHomeomorph f) :=
  rfl

/-- The change of key: a principal matching pair `(f, t)` at `a` gives the
matching pair `(f ∘ Y.changeGL, t)` at `b`, and the twisted distribution at
`f` is `β` times the twisted character at `b` of the pulled-back test. -/
theorem KeyChange.key (hT : TransportMatchingStatement.{t,v,k,i,g,r,o,a,uE,uX})
    {a b : Key K} {β : ℂ} (X : KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H a b β) (f)
    (t : B.S.ConnectedTest (B.P a).group) (t' : B.S.ConnectedTest (B.P b).group) (ht : HEq t t')
    (hm : (D.L a).matching (D.L a).principal f t) :
    ∃ f', (D.L b).matching (D.L b).principal f' t' ∧
      X.twisted f = β * (D.L b).extendedTheta f' := by
  have h1 := hT X.Y X.hg (changeGL_symm_twist D H X.Y) X.rows X.rows'
  have h2 := h1 X.presents X.presents'
  have h3 := h2 X.change
  have h4 := h3 X.haar
  have h5 := h4 f t t' ht hm
  refine ⟨Hecke.TestFunction.pullback X.Y.changeGL.toHomeomorph f, h5, ?_⟩
  exact X.terminal _

end Keys
end MixedComparisonKeys

open MixedComparisonKeys

/-- AGIKMS Lemma 4.4.4 for a pair `(y, x)` with the Aubert duality `J`, the
form used for the inducing comparison of §7.6 case (c). The duality of the
comparison and of its positive factors is `J.dual`, which is assumed
surjective. At every `s` the change of the positive key is a GL transport
`Kc s` with terminal sign `β s`, and the positive twisted distribution at `y`
is `(Kc s).twisted`. The remaining hypotheses are those of
`MixedComparisonAssemblyStatement`, the determinant compatibility of `move` and
`J.sign ^ 2 = 1` on the group of `y`. Then there is a comparison with
identification `move`, duality `J.dual`, signs `J.sign` and negative factors
`(N s).factor`. -/
def MixedInducingComparisonStatement : Prop :=
  MixedComparisonAssemblyStatement.{t,v,k,i,g,r,o,a,n} →
  TransportMatchingStatement.{t,v,k,i,g,r,o,a,uE,uX} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (R : InfinitesimalData.{t,v,k,n} B.C) (J : B.Duality) (y x : Key K)
    (onto : ∀ H, Function.Surjective (J.dual H))
    (hg : (B.P x).group = (B.P y).group) (move : A (B.P y).I ≃+ A (B.P x).I),
    (∀ s, (B.P x).family.det (move s) = (B.P y).family.det s) →
    (∀ π, J.sign (B.P y).group π ^ 2 = 1) →
    (B.C.kind (B.P x).group = .evenO →
      B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
        Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
        (∀ π, irrEquiv J onto hg.symm (t.twist π) = t'.twist (irrEquiv J onto hg.symm π)) ∧
        ∀ π, J.sign _ (t.twist π) = J.sign _ π) →
    ∀ (hp : ∀ s, (D.E x (move s)).split.pos.param.group = (D.E y s).split.pos.param.group)
      (β : A (B.P y).I → ℂ) {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uE} ℓ}
      (H : Q.TopologicalData)
      (Kc : ∀ s, KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H (D.choice y s).pos.key (D.choice x (move s)).pos.key (β s)),
    (∀ s π, J.sign (D.E y s).split.pos.param.group π ^ 2 = 1) → (∀ s, β s ^ 2 = 1) →
    (∀ s, D.ECR1 (D.choice y s).pos.key) → (∀ s, D.ECR1 (D.choice x (move s)).pos.key) →
    (∀ s, D.PrincipalAubert (D.choice y s).pos.key J
      (D.L (D.choice y s).pos.key).extendedTheta (Kc s).twisted) →
    (∀ s (t : B.S.ConnectedTest (D.choice x (move s)).pos.factor.param.group), ∃ f,
      (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f
        ((D.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))) →
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).pos.key).group),
      J.virtual (B.P (D.choice y s).pos.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
    ∀ N : ∀ s, PacketTable.Transfers.Negative D R J y x s (move s),
    (∀ s π (f : B.S.ConnectedTest (B.P (D.choice y s).neg.key).group),
      J.virtual (B.P (D.choice y s).neg.key) 0 π f.val =
        J.sign _ π * B.S.theta _ (J.dual _ π) f.val) →
    (∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
      ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P x).group) (h : Fin n → (D.E x (move s)).Tests),
        (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
        ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (D.E x (move s)).Matches (t j) (h j)) →
    (∀ s (f : B.S.Test (B.P x).group) (h : (D.E x (move s)).Tests),
      B.S.Support (B.P x) (move s) f → (D.E x (move s)).Matches f h →
        B.S.Support (B.P y) s (hg ▸ f) ∧
        ∃ h' : (D.E y s).Tests, (D.E y s).Matches (hg ▸ f) h' ∧
          HEq h'.1 h.1 ∧ HEq h'.2 h.2) →
    (∀ s, D.EndoscopicAubert y J s) → D.ECR2 y →
    (∀ s π f, B.S.Support (B.P y) s f →
      J.virtual (B.P y) s π f = J.sign _ π * B.S.theta _ (J.dual _ π) f) →
    ∃ P : MixedPairing.Comparison D y x, P.move = move ∧
      (∀ π, HEq (P.dual π) (J.dual _ π)) ∧ P.sign = J.sign _ ∧
      ∀ s, HEq (P.neg s) (N s).factor

set_option maxHeartbeats 2000000 in
/-- `MixedBranchFactorsStatement` with the common Aubert duality `Jd`, the form
used for the ambient comparison of §7.6 case (c). The duality of the comparison
and of its positive factors is `Jd.dual`, which is assumed surjective; the
changes of the positive keys are GL transports `Kc s` with terminal signs
`β s`, and the positive twisted distributions are `(Kc s).twisted`. The
remaining hypotheses are those of `MixedBranchFactorsStatement`. Then there is a
comparison `T` for `(y, x)` with identification `move`, duality `Jd.dual` and
negative factors `(Nn s).factor`, which carries the factor inputs
`MixedBranch.Factors`. -/
def MixedAmbientComparisonStatement : Prop :=
  MixedComparisonAssemblyStatement.{t,v,k,i,g,r,o,a,n} →
  MixedBranchFactorsStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} →
  TransportMatchingStatement.{t,v,k,i,g,r,o,a,uE,uX} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}
    (E : MixedGamma.Expansion c.X C X)
    (R₀ : InfinitesimalData.{t,v,k,n} B.C) (Jd : B.Duality)
    (onto : ∀ H, Function.Surjective (Jd.dual H))
    (hG : (B.P x).group = (B.P y).group) (move : A (B.P y).I ≃+ A (B.P x).I),
    (∀ s, (B.P x).family.det (move s) = (B.P y).family.det s) →
    (∀ π, Jd.sign (B.P y).group π ^ 2 = 1) →
    (B.C.kind (B.P x).group = .evenO →
      B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
        Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
        (∀ π, irrEquiv Jd onto hG.symm (t.twist π) = t'.twist (irrEquiv Jd onto hG.symm π)) ∧
        ∀ π, Jd.sign _ (t.twist π) = Jd.sign _ π) →
    ∀ (hp : ∀ s, (J.E x (move s)).split.pos.param.group = (J.E y s).split.pos.param.group)
      (β : A (B.P y).I → ℂ) {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uE} ℓ}
      (H : Q.TopologicalData)
      (Kc : ∀ s, KeyChange.{g,r,i,o,t,v,k,a,uE,uX} J H (J.choice y s).pos.key (J.choice x (move s)).pos.key (β s)),
    (∀ s π, Jd.sign (J.E y s).split.pos.param.group π ^ 2 = 1) → (∀ s, β s ^ 2 = 1) →
    (∀ s, J.ECR1 (J.choice y s).pos.key) → (∀ s, J.ECR1 (J.choice x (move s)).pos.key) →
    (∀ s, J.PrincipalAubert (J.choice y s).pos.key Jd
      (J.L (J.choice y s).pos.key).extendedTheta (Kc s).twisted) →
    (∀ s (t : B.S.ConnectedTest (J.choice x (move s)).pos.factor.param.group), ∃ f,
      (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f
        ((J.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))) →
    (∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).pos.key).group),
      Jd.virtual (B.P (J.choice y s).pos.key) 0 π f.val =
        Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val) →
    ∀ Nn : ∀ s, J.Negative R₀ Jd y x s (move s),
    (∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).neg.key).group),
      Jd.virtual (B.P (J.choice y s).neg.key) 0 π f.val =
        Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val) →
    (∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
      ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P x).group) (h : Fin n → (J.E x (move s)).Tests),
        (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
        ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (J.E x (move s)).Matches (t j) (h j)) →
    (∀ s (f : B.S.Test (B.P x).group) (h : (J.E x (move s)).Tests),
      B.S.Support (B.P x) (move s) f → (J.E x (move s)).Matches f h →
        B.S.Support (B.P y) s (hG ▸ f) ∧
        ∃ h' : (J.E y s).Tests, (J.E y s).Matches (hG ▸ f) h' ∧
          HEq h'.1 h.1 ∧ HEq h'.2 h.2) →
    (∀ s, J.EndoscopicAubert y Jd s) → J.ECR2 y →
    (∀ s π f, B.S.Support (B.P y) s f →
      Jd.virtual (B.P y) s π f = Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f) →
    ∀ (b : B.C.Block), (B.P x).minus (p.component p.flipAll) = {b} →
    ∀ (e : R₀.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup c.X.D.factors.F c.X.D.factors.E)),
    (∀ cl, (match c.X.D.factors.lift with
      | none => dualBasisEquiv (e cl)
      | some q => q.conjugateDual (e cl)) = e (R₀.dual cl)) →
    (R₀.classes b).map e = infinitesimalClasses (aClassOf c.X.D.factors.gl) →
    ∀ ε : ℂ, (∀ i, HasParity c.X.D.factors.action (c.blocks.block i).A.val ε) →
    HasParity c.X.D.factors.action c.X.D.factors.gl.val ε →
    ∀ (σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field)
      (hσ : σ * σ = 1)
      (hc : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology; Continuous σ),
    (σ = 1 ↔ c.X.D.factors.lift = none) →
    ∀ (ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E), (∀ e, ψW (σ e) = ψW e) →
    ∀ (cor : Correspondence.FullMap.{u,uc,max u ul}
      (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))),
    Correspondence.IsFullCorrespondence (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
      cor →
    (∀ F₀ : MixedPairing.Factor (J.E y 0).posPacket (J.E x (move 0)).posPacket,
      F₀.dual = irrEquiv Jd onto (hp 0).symm → F₀.sign = Jd.sign _ → F₀.beta = β 0 →
      ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor Y.X J (J.choice y 0).pos.eq
        (J.choice x (move 0)).pos.eq F₀) →
    (∀ F₀ : MixedPairing.Factor (J.E y (move.symm (p.component p.flipAll))).posPacket
        (J.E x (move (move.symm (p.component p.flipAll)))).posPacket,
      F₀.dual = irrEquiv Jd onto (hp (move.symm (p.component p.flipAll))).symm →
      F₀.sign = Jd.sign _ → F₀.beta = β (move.symm (p.component p.flipAll)) →
      ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor
        (fun i : Fin Y.m => Y.X i.castSucc) J
        (J.choice y (move.symm (p.component p.flipAll))).pos.eq
        (J.choice x (move (move.symm (p.component p.flipAll)))).pos.eq F₀) →
    ∃ T : MixedPairing.Comparison J y x, T.move = move ∧
      (∀ π, HEq (T.dual π) (Jd.dual _ π)) ∧ (∀ s, HEq (T.neg s) (Nn s).factor) ∧
      Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ) (hg := hg)
        E T)

/-- The inducing and the ambient comparison of §7.6 case (c), with the common
Aubert duality. -/
def MixedComparisonPairStatement : Prop :=
  MixedInducingComparisonStatement.{g,r,i,o,t,v,k,a,n,uE,uX} ∧
  MixedAmbientComparisonStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,uE,uX}

end Langlands.Endoscopy.CoTempered
