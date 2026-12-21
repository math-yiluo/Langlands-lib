import Langlands.Endoscopy.CoTempered.GoodPartKeys
import Langlands.Endoscopy.CoTempered.MixedShift
import Langlands.Endoscopy.CoTempered.StarPacketFamily

/-! # The two smaller presentations in the mixed step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open scoped Classical
universe u g r i o w t v k a l
namespace MixedKeys

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

/-- Good type as read from the parity of an original block on this line. -/
def allowed (b : W) (r : ℕ) : Prop := ∃ n, (b,n) ∈ c.X.φ₀ ∧ n % 2 = r

/-- The identification of tensor labels with catalog blocks. Only the original
lines and the GL line are used. The determinant formula is needed over the
base field and only for blocks of good parity. -/
structure Names where
  block : W × ℕ+ × ℕ+ → B.C.Block
  flip : Equiv.Perm B.C.Block
  original : ∀ j, block (c.blocks.label j,1,⟨_,B.C.arthurPos ((B.P c.pres.residual).block j)⟩) =
    (B.P c.pres.residual).block j
  gl : block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j
  swap : ∀ b, (b = c.X.block ∨ ∃ n, (b,n) ∈ c.X.φ₀) → ∀ l m,
    flip (block (b,l,m)) = block (b,m,l)
  dim : ∀ b, (b = c.X.block ∨ ∃ n, (b,n) ∈ c.X.φ₀) → ∀ l m : ℕ+,
    B.C.dim (block (b,l,m)) = c.X.dim b * l.val * m.val
  self : B.C.dualConj (block (c.X.block,c.X.D.factors.b,1)) = block (c.X.block,c.X.D.factors.b,1)
  good : ∀ b (l m : ℕ+), allowed c b ((l.val + m.val - 1) % 2) →
    B.C.goodType (B.P c.pres.residual).group (block (b,l,m))
  χ : W → B.C.U →* ℂˣ
  square : K = none → ∀ z ∈ c.X.φ₀, χ z.1 ^ 2 = 1
  det : K = none → ∀ M : MixedReplacement.Blocks W,
    (∀ z ∈ M, allowed c z.1 ((z.2.1.val + z.2.2.val - 1) % 2)) →
    B.C.det (M.map block) = (M.map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod

/-- The presentation `p` uses the original GL factor, `q` its swap. Both
parameters and the two inducing parameters correspond under `flip`. -/
structure Pair (I : Names c) (D : MixedReplacement W) where
  x : Key K
  y : Key K
  p : B.Presentation x
  q : B.Presentation y
  one : p.t = 1
  one' : q.t = 1
  gl : ∀ j, p.gl j = c.pres.gl c.T.j
  gl' : ∀ j, q.gl j = I.flip (c.pres.gl c.T.j)
  change : RankChange c.key.G x.G
  change₀ : RankChange c.pres.residual.G p.residual.G
  group : y.G = x.G
  group₀ : q.residual.G = p.residual.G
  smaller : x.G.degree < c.key.G.degree
  degree : p.residual.G.degree = MixedReplacement.degree c.X.dim D.blocks.residual
  pure : (B.P p.residual).bad = 0
  pure' : (B.P q.residual).bad = 0
  inducing : (B.P p.residual).blocks = (MixedReplacement.swap D.blocks.residual).map I.block
  inducing' : (B.P q.residual).blocks = D.blocks.residual.map I.block
  ambient : (B.P x).blocks = (MixedReplacement.swap D.ambient).map I.block
  ambient' : (B.P y).blocks = D.ambient.map I.block
  swap₀ : (B.P p.residual).blocks.map I.flip = (B.P q.residual).blocks
  swap : (B.P x).blocks.map I.flip = (B.P y).blocks

end MixedKeys

/-- Construct the smaller mixed presentation and its hatted counterpart,
including the ambient GL pair even when that pair has the other type. -/
def MixedKeysStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseC → StandardRange B → ∀ (I : MixedKeys.Names c) (dual : W → W)
      (hρ : dual C.ρ = C.ρ) (hg : dual c.X.block = c.X.block),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    Nonempty (MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg))

#check MixedKeysStatement
end Langlands.Endoscopy.CoTempered
