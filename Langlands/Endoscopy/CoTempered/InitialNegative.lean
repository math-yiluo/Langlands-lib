import Langlands.Endoscopy.CoTempered.InitialAction
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.LocalField.PadicBridge

/-! # Literal segment representatives for the reflected Jacquet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear ECR AubertLevi InitialAction
open scoped Classical
universe t v k i g r o w u
set_option maxHeartbeats 3000000

/-- Choose one table of exact negative twists, retaining the original representative
at exponent zero on the specified self-dual lines. -/
def InitialNegativeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {W : Type w} [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Y : F.TopologicalData),
    letI := Y.topology
    ∀ (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
      (J : TableJacquetData B F.Carrier W) (S : JacquetTable B W) (δ : B.Duality)
      (U : Equiv.Perm (TableIrr B)) (use : W → Prop)
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n F.Carrier) → Prop),
      let φ := fun b => dualAction (J.rank b) c hc hc'
      let N := fun b d => transport U (S.jac b d)
      JacquetHead.Action δ U → J.AttachedRank att → J.SegAttached Y.toLocalFieldData att →
      J.Actual S.jac → Entries J φ δ →
      (∀ b, use b → ∀ A, att b (J.rank b) A →
        Nonempty ((SmoothRep.pullback (φ b) A).representation.Equiv A.representation)) →
      ∃ L : TableJacquetData B F.Carrier W, L.levi = J.levi ∧ L.rank = J.rank ∧ L.Actual N ∧
        (∀ b, use b → HEq (J.seg b 1) (L.seg b 1)) ∧
        ∀ (x : TableIrr B) (dim : W → ℕ) (ξ : Multiset (W × ℕ))
          (C : ClassicalParabolics F.Carrier (B.Y.group x.1).X),
          J.LeviMatch x.1 C → (∀ b d, 2 ≤ d → (b,d) ∈ ξ → J.rank b = dim b) →
          ∃ Z : NegativeModels Y x N dim ξ, Z.C = C ∧ Z.N = L

end Langlands.Endoscopy.CoTempered
