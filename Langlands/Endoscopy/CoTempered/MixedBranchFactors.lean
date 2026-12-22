import Langlands.Endoscopy.CoTempered.MixedBranch
import Langlands.Endoscopy.CoTempered.MixedComparisonAssembly

/-! # The factor inputs of the marked comparison from the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n

set_option maxHeartbeats 2000000 in
/-- Assume `MixedComparisonAssemblyStatement`. For the pair `(y, x)` of the marked
comparison, with the hypotheses of that statement for the identification `move` and the
duality `irr`, the data of the co-tempered negative sides at the flip, the field
normalizations, and positive factor inputs at `0` and at the flip for every factor
comparison with the duality, signs and scalar of the assembly, there is a comparison `T`
of AGIKMS Lemma 4.4.4 with identification `move`, duality `irr` and negative factors
`(Nn s).factor`, which carries the factor inputs `MixedBranch.Factors`. -/
def MixedBranchFactorsStatement : Prop :=
  MixedComparisonAssemblyStatement.{t,v,k,i,g,r,o,a,n} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}
    (E : MixedGamma.Expansion c.X C X)
    (R₀ : InfinitesimalData.{t,v,k,n} B.C) (Jd : B.Duality)
    (hG : (B.P x).group = (B.P y).group) (move : A (B.P y).I ≃+ A (B.P x).I)
    (irr : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group),
    (∀ s, (B.P x).family.det (move s) = (B.P y).family.det s) →
    (∀ π, Jd.sign (B.P y).group π ^ 2 = 1) →
    (∀ π, HEq (irr π) (Jd.dual _ π)) →
    (B.C.kind (B.P x).group = .evenO →
      B.S.ComponentTests (B.P x).group ∧
      ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
        Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
        (∀ π, irr (t.twist π) = t'.twist (irr π)) ∧
        ∀ π, Jd.sign _ (t.twist π) = Jd.sign _ π) →
    ∀ (hp : ∀ s, (J.E x (move s)).split.pos.param.group = (J.E y s).split.pos.param.group)
      (pdual : ∀ s, B.S.Irr (J.E y s).split.pos.param.group ≃
        B.S.Irr (J.E x (move s)).split.pos.param.group)
      (β : A (B.P y).I → ℂ)
      (Tw : ∀ s, PacketTable.AubertFamily.Twisted J (J.choice y s).pos.key),
    (∀ s π, HEq (pdual s π) (Jd.dual _ π)) →
    (∀ s π, Jd.sign (J.E y s).split.pos.param.group π ^ 2 = 1) → (∀ s, β s ^ 2 = 1) →
    (∀ s, J.ECR1 (J.choice y s).pos.key) → (∀ s, J.ECR1 (J.choice x (move s)).pos.key) →
    (∀ s, J.PrincipalAubert (J.choice y s).pos.key Jd
      (J.L (J.choice y s).pos.key).extendedTheta (Tw s)) →
    (∀ s (t : B.S.ConnectedTest (J.choice x (move s)).pos.factor.param.group), ∃ f,
      (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f
        ((J.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))) →
    (∀ s f (t : B.S.ConnectedTest (J.choice x (move s)).pos.factor.param.group),
      (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f
        ((J.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t)) →
      ∃ f', (J.L (J.choice x (move s)).pos.key).matching
          (J.L (J.choice x (move s)).pos.key).principal f'
          ((J.choice x (move s)).pos.atKey rfl t) ∧
        Tw s f = β s * (J.L (J.choice x (move s)).pos.key).extendedTheta f') →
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
      F₀.dual = pdual 0 → F₀.sign = Jd.sign _ → F₀.beta = β 0 →
      ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor Y.X J (J.choice y 0).pos.eq
        (J.choice x (move 0)).pos.eq F₀) →
    (∀ F₀ : MixedPairing.Factor (J.E y (move.symm (p.component p.flipAll))).posPacket
        (J.E x (move (move.symm (p.component p.flipAll)))).posPacket,
      F₀.dual = pdual (move.symm (p.component p.flipAll)) → F₀.sign = Jd.sign _ →
      F₀.beta = β (move.symm (p.component p.flipAll)) →
      ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor
        (fun i : Fin Y.m => Y.X i.castSucc) J
        (J.choice y (move.symm (p.component p.flipAll))).pos.eq
        (J.choice x (move (move.symm (p.component p.flipAll)))).pos.eq F₀) →
    ∃ T : MixedPairing.Comparison J y x, T.move = move ∧ T.dual = irr ∧
      (∀ s, HEq (T.neg s) (Nn s).factor) ∧
      Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ) (hg := hg)
        E T)

end Langlands.Endoscopy.CoTempered
