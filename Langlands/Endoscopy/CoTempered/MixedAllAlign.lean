import Langlands.Endoscopy.CoTempered.MixedAllMove
import Langlands.Endoscopy.CoTempered.MixedAllRange
import Langlands.Endoscopy.Classification.SwapSide

/-! # Matching the twisted endoscopic sides in the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllAlign
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open scoped Classical
universe u g r i o w t v k a l m n

/-- What it means for two actual twisted sides to correspond. The last
field applies whenever the first side admits a co-tempered swap. -/
structure Matched {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (τ : Equiv.Perm B.C.Block)
    {x y : Key K} {N N' : Multiset B.C.Block} (p : B.Side x N) (q : B.Side y N') : Prop where
  group : q.key.G = p.key.G
  twist : q.factor.eta = p.factor.eta
  blocks : (B.P q.key).blocks = (B.P p.key).blocks.map τ
  key : ∀ d : B.Swap p.key, q.key = d.original

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P)

/-- Packet bounds and ordered side comparisons on the same occurrence map. -/
structure Aligned (G : Index (Quadratic V)) : Prop where
  facts : MixedAllRange.Facts P G
  pos : ∀ s, Matched I.flip ((L.transfer K).choice P.x (T.move s)).pos
    ((L.transfer K).choice P.y s).pos
  neg : ∀ s, Matched I.flip ((L.transfer K).choice P.x (T.move s)).neg
    ((L.transfer K).choice P.y s).neg

variable {T}

/-- The twisted singleton is the family's original key on the source side. -/
def Aligned.singleton (A : Aligned T G)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,n} (L.table K) G.degree)
    (common : MixedAllFactors.Conditions (L.transfer K) U.J P.y P.x T.move)
    (assigned : U.Assigned) (star : U.Star) :
    let s := T.move.symm (P.p.component P.p.flipAll)
    (L.transfer K).Negative U.R U.J P.y P.x s (T.move s) :=
  A.facts.singleton T.move U common assigned star ((A.neg _).key _)

/-- At every component label both positive principal identities are in range. -/
theorem Aligned.principal (A : Aligned T G) (s : Packet.A ((L.table K).P P.y).I) :
    (L.transfer K).ECR1 ((L.transfer K).choice P.y s).pos.key ∧
    (L.transfer K).ECR1 ((L.transfer K).choice P.x (T.move s)).pos.key :=
  ⟨(A.facts.source.pos s).2, (A.facts.target.pos _).2⟩

/-- Recover all twisted group and key comparisons from common twists
and choices depending on the ordered sign and Weil character. -/
def AllAlignStatement : Prop :=
  MixedAllRange.AllRangeStatement.{u,g,r,i,o,w,t,v,k,a,l} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P) {F : Type m} [Group F] [TopologicalSpace F]
    {ρ : ∀ b, ARep nonarchimedean F ((L.table K).C.dim b)} (M : (L.table K).TensorCatalog ρ),
    I.flip = M.exchange → PacketCoordinates.InRange G c.key → L.PacketInput G →
    StandardRange (L.table K) → PacketCoordinates (L.table K) →
    (L.table K).CommonTwist ρ → (L.transfer K).WeilChoices ρ P.x.G → Aligned T G

end Langlands.Endoscopy.CoTempered.MixedAllAlign
