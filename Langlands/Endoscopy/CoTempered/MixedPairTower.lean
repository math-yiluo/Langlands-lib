import Langlands.Endoscopy.CoTempered.MixedPairSegment
import Langlands.Endoscopy.CoTempered.MixedTableSystem
import Langlands.Endoscopy.CoTempered.StarPairPacket

/-! # The bounded Jacquet tower for the even predecessor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear AubertLevi
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open StarPairColumn StarPairShortening MixedEndpoint JacquetBlocks
open scoped Classical
universe t v k i g r o a w u s
set_option maxHeartbeats 5500000
namespace MixedPairTower

/-- One family for all eligible insertions, all higher cuspidal derivatives
and the specified pair with its shortened multiplicities. -/
structure Result {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
    (O : J.Operators) {W : Type w} [DecidableEq W] (T : JacquetTable B W)
    (σ : TableOcc B) (N : ℕ) {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (ρ : W) (d : ℕ) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)) where
  Ω : MixedTail.Scope T.spectrum
  sys : MixedComponentSelectionTable.System.{g,max g u r,i,o,w,t,v,k,u,s} T D Ω σ.key.G
  degree : ∀ τ : TableOcc B, dim D.rank (τ.param T.L) = τ.key.G.degree
  Y : InitialBounded.Segment Ω.spectrum ρ d
  full : Y.A = A
  positive : Y.L = U
  negative : Y.R = Z
  short : Y.B = I
  size : Y.weight = weight D.rank
  cap : Y.cap = N
  simple : ∀ b, Y.weight (Ω.spectrum.param b + added ρ d 2) ≤ Y.cap →
    ∀ z, Y.B (atom (Ω.spectrum.code b)) z ≤ 1
  branch : ∀ (F : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ)),
    (∀ τ : TableOcc B, InFamily σ τ.key → τ.key.G.degree + dim D.rank extra ≤ N →
      Raise O T.L F extra τ N) → InitialBounded.Within Ω.spectrum F extra Y.weight Y.cap
  cusp : ∀ e, 2 ≤ e → TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ e → ∃ J, CuspidalDerivative (T.jac ρ e) J
end MixedPairTower

/-- Use the cut packet hypothesis for the presentations and the original
component and pairing hypotheses for the scope. The support geometry on
the chosen line serves also at the higher exponents. -/
def MixedPairTowerStatement : Prop :=
  MixedTableSystemStatement.{u,g,max g u r,i,o,w,t,v,k,a,u,s} →
  MixedTableScopeStatement.{u,g,max g u r,i,o,w,t,v,k,u} →
  TableSeparationStatement.{u,g,max g u r,i,o,w,t,v,k} →
  StarPairPacketStatement.{t,v,k,i,g,r,o,a,w,u} →
  MixedPairSegmentStatement.{t,v,k,i,g,max g u r,o,a,w} →
  StarSupportDerivativeStatement.{t,v,k,i,g,r,o,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    let O := R.ops G.extension
    R.PacketInput G → L.ComponentTemperedInput G → StarTablePairings L G →
    (∀ x : Key G.extension, (B.group x).AbelianIndexTwo → x.G.degree ≤ 2) →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (T : JacquetTable B W),
    BlockTraceCatalog B → (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels T.L basis x e)) →
    (∀ ξ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g u r,o,w,s} T.L ξ T.jac) →
    ∀ {E : Type u} [Field E] (P : LocalFieldData E),
    letI := P.topology
    ∀ (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached P attached → (∀ b, D.rank b = (basis b).1.val) → 2 ≤ d → D.Tower →
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') → D.Actual T.jac →
    ∀ σ : TableOcc B, σ.key.G.SameFamily G → ∀ A U Z I,
    PairDerivative (T.jac ρ d) A U Z I → (∀ q, I (atom q) ≠ 0) →
    (∀ τ : TableOcc B, InFamily σ τ.key → τ.key.G.degree + 2 * (D.rank ρ * d) ≤ G.degree →
      Raise O T.L A (Multiset.replicate 2 (ρ,d)) τ G.degree) →
    Short O T.L σ D.rank I ρ d G.degree →
    (∀ τ : TableOcc B, InFamily σ τ.key → 2 ≤ (τ.param T.L).count (ρ,d) → D.PairTarget O T.L A ρ d τ) →
    Nonempty (MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O T σ G.degree D ρ d A U Z I)

#check MixedPairTowerStatement
end Langlands.Endoscopy.CoTempered
