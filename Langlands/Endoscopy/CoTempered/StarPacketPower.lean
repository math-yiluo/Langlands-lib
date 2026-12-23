import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # Divisibility and full powers on the source packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open scoped Classical
universe t v k i g r o w u

/-- A supported character identity implies factorial divisibility on every
member of the source packet. This suffices to construct the full derivative
in the original spectrum. -/
def StarPacketPowerStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {L : TableLabels B W} {σ : TableOcc B} {ρ : W} {d : ℕ}
    (C : TableShortening L σ ρ d) (code : Function.Injective (TableOcc.code (B := B)))
    (D : TableJacquetData B E W) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    let n := (σ.param L).count (ρ,d)
    (∀ M, D.Reaches ρ (B.P σ.key).group n M → M = (B.P C.key).group) →
    Function.Injective (B.packet σ.key).pairing → Function.Bijective (B.packet C.key).pairing →
    B.Independent C.key → (B.C.kind (B.P C.key).group = .evenO →
      B.S.TwistComparison (B.packet σ.key) (B.packet C.key) (C.matrix jac)) →
    B.S.SupportedIdentity (B.packet σ.key) (B.packet C.key) (project C.row.f) (C.matrix jac) →
    (∀ j q, n.factorial ∣ (jac ρ d ^ n)
      (Finsupp.single (tableFiber B (B.P σ.key).group ((B.packet σ.key).label j)) 1) q) ∧
    Nonempty ((tableSpectrum B L code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d)

end Langlands.Endoscopy.CoTempered
