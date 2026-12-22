import Langlands.Endoscopy.CoTempered.StarSpectral
import Langlands.Endoscopy.CoTempered.TableDerivative
import Langlands.Endoscopy.CoTempered.JacquetOddRestriction
import Langlands.Endoscopy.Classification.LocalIndependence

/-! # Jacquet tables in the bounded tempered range -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open scoped Classical
universe t v k i g r o a w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]

/-- The power comparison on two group fibers, before using packet bijections
or independence of characters. -/
structure StarTablePower (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)
    (L : TableLabels B W) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (σ : TableOcc B) (ρ : W) (d : ℕ) where
  cut : TableShortening L σ ρ d
  route : ∀ M, D.Reaches ρ (B.P σ.key).group ((σ.param L).count (ρ,d)) M →
    M = (B.P cut.key).group
  integral : 1 < (σ.param L).count (ρ,d) → ∀ π q, ((σ.param L).count (ρ,d)).factorial ∣
    (jac ρ d ^ (σ.param L).count (ρ,d)) (Finsupp.single (tableFiber B (B.P σ.key).group π) 1) q
  twist : B.C.kind (B.P cut.key).group = .evenO →
    B.S.TwistComparison (B.packet σ.key) (B.packet cut.key) (cut.matrix jac)
  supported : B.S.SupportedIdentity (B.packet σ.key) (B.packet cut.key) (project cut.row.f)
    (cut.matrix jac)

/-- The two induction restriction laws at a vanishing odd power. -/
def StarTableRestrictions (X : JacquetSpectrum.{w,t,v} W) : Prop :=
  ∀ σ ρ d, 2 ≤ d → Odd ((X.param σ).count (ρ,d)) →
    X.power ρ d σ ((X.param σ).count (ρ,d)) = 0 →
    ∃ (r : X.Rep) (G : Module.End ℕ (X.U →₀ ℕ))
      (D : PreviousDerivative (X.jac ρ d) (X.code σ) ((X.param σ).count (ρ,d))),
      CuspidalDerivative (X.jac ρ d) G ∧ D.r = X.code r ∧
      PairRestriction X.system X.code r (D.A ^ D.l)
        (Multiset.replicate ((X.param σ).count (ρ,d) - 1) (ρ,d)) ∧
      PairRestriction X.system X.code r (D.B ^ D.l)
        (JacquetBlocks.added ρ d ((X.param σ).count (ρ,d) - 1))

/-- Jacquet operators on the actual group fibers with the character and
restriction comparisons needed at present blocks. -/
structure StarTableData (B : PacketTable.{t,v,k,i,g,r,o} K) (E : Type u) [Field E]
    [TopologicalSpace E] {W : Type w} [DecidableEq W] (M : TableLabels B W) where
  D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W
  jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  actual : D.Actual jac
  powers : ∀ σ ρ d, 2 ≤ d → (ρ,d) ∈ TableOcc.param M σ →
    Nonempty (StarTablePower D M jac σ ρ d)
  restrictions : ∀ code, StarTableRestrictions (tableSpectrum B M code jac)

/-- Bijections on the tempered range of a local assignment. -/
def StarTablePairings (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V)) : Prop :=
  ∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    (L.table H.extension).PairingBijection (H.key φ)

/-- Construct the Jacquet table on the prescribed labels and operators,
including the penultimate derivative at a vanishing odd power. -/
def StarJacquetTableStatement : Prop :=
  StarSpectralStatement.{t,v,k,i,g,r,o,a} → LocalIndependenceStatement.{t,v,k,i,g,r,o} →
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G → StarSpectral.InRange (L.transfer K) G.degree →
    let R := StarBounded.cut G.degree L
    let B := R.table K
    StarTablePairings R G ∧
    (∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group, (B.packet y).label j⟩ → (B.P y).bad = 0) ∧
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
      {M : TableLabels B W} (A : StarTableData B E M),
      ∃ T : JacquetTable B W, T.L = M ∧ T.jac = A.jac ∧ T.Previous

end Langlands.Endoscopy.CoTempered
