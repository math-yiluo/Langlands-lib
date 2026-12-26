import Langlands.Endoscopy.CoTempered.MixedHeadMaps

/-! # Simultaneous mixed and diagonal comparisons at the two ranks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MixedKeys MixedPlane
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y e : Key K} (q : B.Presentation y)
    (p : B.Presentation e) (x z : Key K) {W : Type w} (M : MixedBlocks W)
    (b : W × ℕ+ × ℕ+ → B.C.Block)

/-- The tempered remainders and both pairs of component maps at once. -/
structure Rows where
  baseTemp : x.G.Tempered x.ψ
  extTemp : z.G.Tempered z.ψ
  base : Maps (B.P x) (B.P q.residual) (B.P p.residual) M b
  ext : Maps (B.P z) (B.P y) (B.P e) {M with base := M.extend M.base} b
  baseLaws : base.Laws
  extLaws : ext.Laws

/-- The marked GL generator is preserved by the ambient restriction in the
ordinary inner presentation. This has no instances to check at bad parity. -/
def Rows.Aligned {q : B.Presentation y} {p : B.Presentation e} {x z : Key K}
    {M : MixedBlocks W} {b : W × ℕ+ × ℕ+ → B.C.Block} (R : Rows q p x z M b)
    (h : B.Presentation z) : Prop :=
  ∀ (good : {j // B.C.goodType (B.P z).group (h.gl j)})
    (new : {j // B.C.goodType (B.P y).group (q.gl j)}),
    R.ext.P.erase (Packet.e (q.places (.inr (new,false)))) = Packet.e (h.places (.inr (good,false)))

end MixedHead

/-- The same diagonal presentation works for all inner choices, including the
split plane whose two keys need not be related by an admissible presentation. -/
def MixedHeadRowsStatement : Prop :=
  MixedDiagonalKeysStatement.{u,g,r,i,o,w,t,v,k,a,l,m} →
  MixedPresentationStatement.{t,v,k,i,g,r,o} → MixedHeadPlacesStatement.{t,v,k,i} →
  MixedHeadMapsStatement.{t,v,k,i,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {I : Names c}
    (P : Pair c I (MixedShift.replacement c.X C id rfl rfl))
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (A : B.TensorCatalog ρ), (∃ line : W → A.T, ∀ z, A.shape (I.block z) = (line z.1,z.2)) →
    C.CaseC → StandardRange B → (∀ x, B.Presents x) →
    let D := MixedShift.replacement c.X C id rfl rfl
    ∃ (e : Key K) (p : B.Presentation e), p.t = 1 ∧ (∀ j k, p.gl j = P.q.gl k) ∧
      e.G = P.y.G ∧ p.residual.G = P.q.residual.G ∧
      p.residual.G.Tempered p.residual.ψ ∧ e.G.Tempered e.ψ ∧
      (∀ j (H : InnerPresentation P.q j ((remainder D).map I.block)),
        ∃ U : MixedHead.Rows P.q p H.p.residual H.z D.blocks I.block, U.Aligned H.p) ∧
      (MixedReplacement.natBlocks D.blocks.base = 0 → ∀ j (H : InnerKeys P.q j),
        Nonempty (MixedHead.Rows P.q p H.base H.z D.blocks I.block))

#check MixedHeadRowsStatement
end Langlands.Endoscopy.CoTempered
