import Langlands.Endoscopy.CoTempered.StarSupportDerivative
import Langlands.Endoscopy.CoTempered.StarPrincipalRow

/-! # Principal tests and support geometry for a row of Jacquet comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests AubertLevi
open StarPrincipalRow
open scoped Classical
universe t v k i g r o a w u z b

/-- The transfer calculations and geometric data used by a row. Only
factors with more than one copy need an inducing-rank calculation. -/
def StarPrincipalRow.OrbitRow {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
    (U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B)
    (D : TableJacquetData B E W) (M : TableLabels B W) (N : ℕ)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) : Prop :=
  ∃ Z : Set (Case.{t,v,k,i,g,max g u r,o,a,w,z,b} U M N jac),
    (∀ p ∈ Z, 1 < p.copies.card →
      0 < D.rank p.ρ ∧ 2 ≤ p.d ∧
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D p.ρ p.d ∧
      (∃ (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm),
        D.SupportGeometry p.ρ (dualAction (D.rank p.ρ) c hc hc')) ∧
      ∀ s : A (B.P p.x).I, (p.copies.filter fun j => s j ≠ 0).card = 1 →
        ∃ s', (B.P p.y).family.det s' = (B.P p.x).family.det s ∧
          Split U Z p.x p.y (jac p.ρ p.d) p.copies s s') ∧
    ∀ s, Split U Z σ.key C.key (jac ρ d)
      (Finset.univ.filter fun j => C.row.label j = (ρ,d)) s (project C.row.f s)

/-- Build the recursive set of scalar data and all comparisons on the row
from the support geometry, ordinary transfers and principal test calculations. -/
def StarSupportRowStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    let B := L.table K
    ∀ {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} [DecidableEq W] (D : TableJacquetData B E W) (M : TableLabels B W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → D.Tower → D.Signs →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    σ.key.G.degree ≤ G.degree → 2 ≤ d → (ρ,d) ∈ σ.param M →
    ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
    StarPrincipalRow.OrbitRow.{t,v,k,i,g,r,o,a,w,u,z,b} (L.transfer K) D M G.degree jac C →
    ∃ Z : Set (ScalarDatum.{t,v,k,i,g,max g ((max g u r)+1),o} B.S),
      ScalarDatum.Recursion Z ∧ ∀ x, ∃ n ∈ Z, ∃ m ∈ Z,
        Nonempty (B.S.JacquetDiagram.{t,v,k,i,g,max g ((max g u r)+1),o,max ((max g u r)+1) g v,i}
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)

end Langlands.Endoscopy.CoTempered
