import Langlands.Endoscopy.CoTempered.StarTableTests
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.CoTempered.StarJacquetTwist
import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.LocalAubertReference

/-! # Recursive Jacquet diagrams on a bounded local packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests
open scoped Classical
universe t v k i g r o a w u z
set_option maxHeartbeats 3000000
namespace StarTableDiagrams
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

/-- A twisted calculation at actual keys of the table. The small orders
require signs. The scalar for a higher order is arbitrary. -/
structure Factor (M : TableLabels B W) (N : ℕ)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) where
  x : Key K
  y : Key K
  tx : x.G.Tempered x.ψ
  ty : y.G.Tempered y.ψ
  hx : x.G.degree ≤ N
  hy : y.G.degree ≤ N
  same : x.G.SameFamily y.G
  ρ : W
  d : ℕ
  copies : Finset (B.P x).I
  selected : copies = Finset.univ.filter fun j => M.label x j = (ρ,d)
  A : StableSubspace.{z,max (r+1) g v} (jac ρ d)
  start : vec B x ∈ A.stable
  finish : vec B y ∈ A.stable
  ε : ℂ
  sign : copies.card ≤ 1 → ε = 1 ∨ ε = -1
  top : divided A.K copies.card (A.T ⟨vec B x,start⟩) = ε • A.T ⟨vec B y,finish⟩
  above : divided A.K (copies.card+1) (A.T ⟨vec B x,start⟩) = 0

variable (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (Z : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac))

/-- The chosen factors must start and finish at the actual ordered splits.
Only the source needs concentration. -/
def Split (x y : Key K) (J : Module.End ℕ (TableIrr B →₀ ℕ)) (copies : Finset (B.P x).I)
    (s : A (B.P x).I) (s' : A (B.P y).I) : Prop :=
  ∃ n ∈ Z, ∃ p ∈ Z,
    n.x = (choice D x s).neg.key ∧ p.x = (choice D x s).pos.key ∧
    n.y = (choice D y s').neg.key ∧ p.y = (choice D y s').pos.key ∧
    n.copies.card = (copies.filter fun j => s j ≠ 0).card ∧
    p.copies.card = (copies.filter fun j => s j = 0).card ∧
    ∃ A₀ : Data (X := n.A.stable) (Y := p.A.stable)
      ((complexEnd (jac n.ρ n.d)).restrict n.A.invariant)
      ((complexEnd (jac p.ρ p.d)).restrict p.A.invariant) J,
      Concentrated A₀ D x s ∧ Tensors A₀ D x s ∧ Tensors A₀ D y s'

/-- Recursion needs only the transfers which separate off a single negative
copy. The determinant condition is for the source and target of that split. -/
def Closed : Prop :=
  ∀ b ∈ Z, 1 < b.copies.card → (∃ H, CuspidalDerivative (jac b.ρ b.d) H) ∧
    ∀ s : A (B.P b.x).I, (b.copies.filter fun j => s j ≠ 0).card = 1 →
      ∃ s', (B.P b.y).family.det s' = (B.P b.x).family.det s ∧
        Split D Z b.x b.y (jac b.ρ b.d) b.copies s s'

/-- The same closed collection may serve every marked vector in one row. -/
def Row (M : TableLabels B W) (N : ℕ) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) : Prop :=
  ∃ T : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac), Closed D T ∧
    ∀ s, Split D T σ.key C.key (jac ρ d)
      (Finset.univ.filter fun j => C.row.label j = (ρ,d)) s (project C.row.f s)

end StarTableDiagrams

/-- Assemble the recursive diagrams required for positive Jacquet powers. -/
def StarTableDiagramsStatement : Prop :=
  StarFactorDiagramsStatement.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z} →
  StarDerivativeBoundStatement.{max (r+1) g v,max g (r+1),i,o} →
  StarSplitDerivativeStatement.{max (r+1) g v,max g (r+1),max g (r+1),i,i,o,o} →
  StarOrdinaryTransferStatement.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z,max g v,a} →
  StarTransferTestsStatement.{max (r+1) g v,max (r+1) g v,max (r+1) g v,max g v} →
  StarTableTestsStatement.{t,v,k,i,g,r,o,a} → LocalIndependenceStatement.{t,v,k,i,g,r,o} →
  StarJacquetTwistStatement.{t,v,k,i,g,r,o,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    let B := L.table K
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
      (D : TableJacquetData B E W) (M : TableLabels B W), D.Signs →
    (∀ σ : TableOcc B, σ.key.G.degree ≤ G.degree) →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
    StarTableDiagrams.Row.{t,v,k,i,g,r,o,a,w,z} (L.transfer K) M G.degree jac C →
    ∃ T : Set (ScalarDatum.{t,v,k,i,g,max g (r+1),o} B.S),
      ScalarDatum.Recursion T ∧ ∀ x, ∃ n ∈ T, ∃ m ∈ T,
        Nonempty (B.S.JacquetDiagram.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,i}
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)

end Langlands.Endoscopy.CoTempered
