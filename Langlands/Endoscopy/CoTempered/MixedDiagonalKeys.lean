import Langlands.Endoscopy.CoTempered.MixedInnerAlternative
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Tempered diagonal keys of the mixed row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys MixedReplacement
open scoped Classical
universe u g r i o w t v k a l m

namespace MixedDiagonalKeys
variable {W : Type w}

/-- View a tempered multiset as blocks with trivial Arthur factor. -/
def discrete (T : TemperedBlockMultiset W) : MixedReplacement.Blocks W := T.map fun z => (z.1,z.2,1)

end MixedDiagonalKeys
open MixedDiagonalKeys

/-- Realize both tempered diagonal parameters in a common one-block presentation,
including when the smaller GL block is of the other type. -/
def MixedDiagonalKeysStatement : Prop :=
  MixedPresentationStatement.{t,v,k,i,g,r,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {I : Names c}
    (P : Pair c I (MixedShift.replacement c.X C id rfl rfl))
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ), (∃ line : W → M.T, ∀ z, M.shape (I.block z) = (line z.1,z.2)) →
    C.CaseC → StandardRange B → (∀ x, B.Presents x) →
    let D := (MixedShift.replacement c.X C id rfl rfl).blocks
    ∃ (e : Key K) (p : B.Presentation e), p.t = 1 ∧ (∀ j k, p.gl j = P.q.gl k) ∧
      e.G = P.y.G ∧ p.residual.G = P.q.residual.G ∧
      (B.P p.residual).blocks = (discrete D.diagonal).map I.block ∧
      (B.P p.residual).bad = 0 ∧
      (B.P e).blocks = (discrete (D.extend D.diagonal)).map I.block ∧
      p.residual.G.Tempered p.residual.ψ ∧ e.G.Tempered e.ψ

#check MixedDiagonalKeysStatement
end Langlands.Endoscopy.CoTempered
