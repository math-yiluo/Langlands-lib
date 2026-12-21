import Langlands.Endoscopy.CoTempered.MixedMarked
import Langlands.Endoscopy.CoTempered.MixedHatted
import Langlands.Endoscopy.CoTempered.MixedSplitInput
import Langlands.Endoscopy.CoTempered.StarPacketC
import Langlands.Endoscopy.CoTempered.MixedBlockShape

/-! # The split comparison of the two marked classes at the same type

In case (c) of Lemma 7.2.3, AGIKMS Lemma 7.6.2 compares the pairings of the hatted smaller
parameter `ψ̂'` and of `ψ'` through the Aubert comparison of Lemma 4.4.4. This file states
that the hatted family, its diagonal decomposition, the two normalized operator families
and the endoscopic element of the comparison exist at the same type. The Aubert comparison
`T` of the two smaller keys is an input. The GL inputs of its two positive factors are
inputs for every hatted family with the properties established by `MixedHattedStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l uc ul

namespace MixedMarkedSplit

/-- The properties of a hatted family given by `MixedHattedStatement`: a diagonal
decomposition for the replacement blocks, positive block dimensions, and block labels `z`
listing the ambient blocks of the replacement, each block being conjugate to the tensor
block of an L-representation trivial on `SL₂` with the catalog constituent of its class. -/
def Hatted {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
    (C : StarChain X.φ₀ X.p₀) {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}
    {p : B.Presentation x} {T : StarKeyData X.D B p} (R : StarCaseRealization X T)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block) {n : ℕ}
    {A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n}
    (Y : MixedSplit.Family X.D.factors.lift A (swapRep X.D.factors.gl)) : Prop :=
  Nonempty (MixedRank.Diagonal X.D.factors.lift Y.X
      (MixedShift.replacement X C dual hρ hg).blocks) ∧
    (∀ j, 0 < Y.d j) ∧
    ∃ z : Fin (Y.m + 1) → W × ℕ+ × ℕ+,
      Finset.univ.val.map z = (MixedShift.replacement X C dual hρ hg).ambient ∧
      ∀ j, ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) h),
        (∀ y : SL₂, τ.val (1, y) = 1) ∧
        matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) τ) =
          {R.basis (z j).1} ∧
        SimConj (fun t => ((Y.X j).val t).val) (arthurBlock τ (z j).2.1 (z j).2.2)

end MixedMarkedSplit

/-- At the same type, the hatted family `Y`, its diagonal decomposition, the normalized
operator families of the split, the endoscopic element `s` with `T.move s` the flip of
the presentation, and the pairedness of the hatted key exist. The inputs are the
statements for the hatted family, the block shape and the GL operators, the parity
`ε` of the original blocks and of the GL block, a Weil family `ρ` with `E.A` conjugate to
`ρ₁ ⊠ S_(d-1) ⊠ S₂`, the character facts below the original degree, a pinned twist `σ`,
a twist-invariant character `ψW`, a full correspondence, an Aubert comparison `T` of the
hatted key `y` with `x` inverse to `A.J.ambient`, the two signs of its negative factors,
and the GL inputs of its positive factors for every hatted family. -/
def MixedMarkedSplitStatement : Prop :=
  MixedHattedStatement.{u,g,r,i,o,w,t,v,k} → MixedBlockShapeStatement.{u} →
  MixedOperatorsGLStatement.{u,uc,ul} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (D' : StarData.{u,g,r,i,o})
    (E : MixedGamma.Expansion c.X C D')
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts} (j : N.Occ)
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    {dual : W → W} {hg : dual c.X.block = c.X.block} {hρ : dual C.ρ = C.ρ}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks),
    C.CaseC →
    ∀ ε : ℂ, (∀ i, HasParity c.X.D.factors.action (c.blocks.block i).A.val ε) →
    HasParity c.X.D.factors.action c.X.D.factors.gl.val ε →
    ∀ {m : W → ℕ}
      (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b)),
    (∀ b (y : SL₂), (ρ b).val (1, y) = 1) →
    matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (ρ C.ρ)) =
      {c.blocks.basis C.ρ} →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) →
    StarMixedFacts R x → y.G = x.G →
    ∀ (σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field)
      (hσ : σ * σ = 1)
      (hc : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology; Continuous σ),
    (σ = 1 ↔ c.X.D.factors.lift = none) →
    ∀ (ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E), (∀ e, ψW (σ e) = ψW e) →
    ∀ (cor : Correspondence.FullMap.{u,uc,max u ul}
      (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))),
    Correspondence.IsFullCorrespondence (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
      cor →
    ∀ T : MixedPairing.Comparison J y x,
    (∀ v, T.dual (A.J.ambient v) = v) →
    (T.neg 0).beta = 1 →
    (T.neg (T.move.symm (p.component p.flipAll))).beta =
      MixedCross.sign c.X.D.factors.lift (fun _ : Fin 1 => swapRep c.X.D.factors.gl) →
    (∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor Y.X J (J.choice y 0).pos.eq
        (J.choice x (T.move 0)).pos.eq (T.pos 0)) →
    (∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ hc ψW cor
        (fun i : Fin Y.m => Y.X i.castSucc) J
        (J.choice y (T.move.symm (p.component p.flipAll))).pos.eq
        (J.choice x (T.move (T.move.symm (p.component p.flipAll)))).pos.eq
        (T.pos (T.move.symm (p.component p.flipAll)))) →
    ∃ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      Nonempty (MixedRank.Diagonal c.X.D.factors.lift Y.X
        (MixedShift.replacement c.X C dual hρ hg).blocks) ∧
      ∃ s : Packet.A (B.P y).I,
        Nonempty (MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,max u ul} c.X.D.factors.lift
          E.A (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ Y T s) ∧
        B.Paired y ∧ T.move s = p.component p.flipAll ∧
        T.dual (A.J.ambient ((B.packet x).label (N.matchOcc j))) =
          (B.packet x).label (N.matchOcc j)

end Langlands.Endoscopy.CoTempered
