import Langlands.Endoscopy.CoTempered.MixedCutProjection
import Langlands.Endoscopy.CoTempered.MixedBlockExchange
import Langlands.Endoscopy.CoTempered.MixedTailInduction

/-! # The two linear inputs for the shortened induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet GeneralLinear
open AllFieldBZ AllFieldBZ.LocalFieldPackage.TopologicalData MixedNestedExchange
open MixedLinearCut MixedBlockExchange
open scoped Classical
universe t v k i o w a
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
namespace MixedSegmentTail
variable {F : LocalFieldPackage.{0}}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,0,0,o} K} {W : Type w} [DecidableEq W]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)

/-- The full segment has the cuspidal rank and length of the selected block. -/
structure Full (T : F.TopologicalData) (r d : ℕ) where
  Δ : Segment.{0,0} T
  rank : Δ.rank = r
  length : Δ.length = d
  large : 2 ≤ d

namespace Full
variable {T : F.TopologicalData} {r d : ℕ} (U : Full T r d)

include U in
theorem pos : 0 < d-1 := by have := U.large; omega
theorem lt : d-1 < U.Δ.length := by have := U.large; rw [U.length]; omega

/-- The negative segment remaining below the positive endpoint. -/
def rest := U.Δ.initial (d-1) U.pos

theorem high : (U.Δ.terminal (d-1) U.lt).degree = r := by
  change (U.Δ.length - (d-1)) * U.Δ.rank = r
  rw [U.rank,U.length,show d - (d-1) = 1 by have := U.large; omega,one_mul]

theorem low : U.rest.degree = r * (d-1) := by
  change (d-1) * U.Δ.rank = _
  rw [U.rank,Nat.mul_comm]

theorem inner (h : 1 < U.rest.length) : (U.rest.terminal 1 h).degree = r * (d-2) := by
  change (d-1-1) * U.Δ.rank = _
  rw [U.rank, Nat.sub_sub, Nat.mul_comm]
end Full

variable (T : F.TopologicalData)
    (D : letI := T.topology; TableJacquetData B F.Carrier W)
    (A R : Module.End ℕ (TableIrr B →₀ ℕ))
    (Y : letI := T.topology
      SmoothRep.{0,0,0} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier))

/-- Realizations of the full segment and its pieces. The two column operators
use the full and interior heads respectively. -/
structure Line where
  U : letI := T.topology; Full T (D.rank C.ρ) C.d
  π : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear U.Δ.degree F.Carrier)
  full : T.IsSegmentHead U.Δ π
  high : letI := T.topology
    T.IsSegmentHead (U.Δ.terminal (C.d-1) U.lt) (U.high.symm ▸ D.seg C.ρ C.d)
  low : letI := T.topology; T.IsSegmentHead U.rest (U.low.symm ▸ Y)
  columns : letI := T.topology; D.InducedColumns π A
  empty : C.d = 2 → R = LinearMap.id
  interior : letI := T.topology
    ∀ h : 1 < U.rest.length,
    ∃ S : SmoothRep.{0,0,0} ℂ (GeneralLinear (U.rest.terminal 1 h).degree F.Carrier),
      T.IsSegmentHead (U.rest.terminal 1 h) S ∧ D.InducedColumns S R

/-- Availability of the listed parabolics and the three block refinements. -/
structure Charts (U : letI := T.topology; Full T (D.rank C.ρ) C.d) : Prop where
  up : letI := T.topology; ∀ n, 0 < n → ∀ G, ∃ H P, D.levi H n G = some P
  split : letI := T.topology
    Groups D (block T (cuts T U.Δ (C.d-1) U.pos U.lt) (sum T U.Δ (C.d-1) U.pos U.lt))
  left : letI := T.topology
    ∀ h : 1 < U.rest.length, Groups D (block T (pair T U.rest h) (total T U.rest h))
  right : letI := T.topology
    ∀ h : 1 < U.rest.length,
    Groups D (block T (fun i => pair T U.rest h i.rev) (revTotal T U.rest h))

/-- The label insertion and coordinate identification for the full induction. -/
structure Presentation (M : JacquetTable B W) {J : PacketTable.Transfers.{t,v,k,i,0,0,o,a} B}
    (O : J.Operators) (U : Line C T D A R Y) (b : TableOcc B) where
  x : Key K
  pres : B.Presentation x
  compatible : O.Compatible x
  src : MixedTable.Fiber M.L pres.residual
  tgt : MixedTable.Fiber M.L x
  keep : ∀ j, M.L.label x (pres.keep j) = M.L.label pres.residual j
  insert : Finset.univ.val.map (fun z => M.L.label x (pres.places (.inr z))) =
    Multiset.replicate 2 (C.ρ,C.d)
  j : (B.packet pres.residual).Occ
  input : b.code = tableFiber B (B.P pres.residual).group ((B.packet pres.residual).label j)
  L : letI := T.topology
    TableLevi B F.Carrier (B.P x).group (B.P pres.residual).group U.U.Δ.degree
  listed : letI := T.topology
    D.levi (B.P x).group U.U.Δ.degree (B.P pres.residual).group = some L
  sub : letI := T.topology; (O.model pres).P ≤ L.P
  same : letI := T.topology
    MixedCutProjection.Matches L U.π (O.model pres) (O.linear.product pres)
end MixedSegmentTail
open MixedSegmentTail

/-- Construct the source and the one-step interchange from the three
refinements and the full and shorter segment columns. -/
def MixedSegmentTailStatement : Prop :=
  MixedCutProjectionStatement.{t,v,k,i,0,o} → MixedLinearCutStatement →
  MixedBlockExchangeStatement.{t,v,k,i,0,0,o,w,0} → MixedTwoStagesStatement.{t,v,k,i,0,0,o,0} →
  MixedNestedExchangeStatement → StarPresentationCountsStatement.{t,v,k,i,0,0,o,a,w,0} →
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
      {B : PacketTable.{t,v,k,i,0,0,o} K} {W : Type w} [DecidableEq W]
      {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (M : JacquetTable B W)
      (D : TableJacquetData B F.Carrier W) {J : PacketTable.Transfers.{t,v,k,i,0,0,o,a} B}
      (O : J.Operators) (A R : Module.End ℕ (TableIrr B →₀ ℕ))
      (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier))
      (U : Line C T D A R Y), D.Tower → Charts C T D U.U →
      (D.seg C.ρ C.d).IsIrreducible ∧ MixedShortExchange.Step D R (D.rank C.ρ * (C.d-2)) Y ∧
      ∀ b : TableOcc B, MixedSegmentTail.Presentation C T D A R Y M O U b →
        Nonempty (MixedTailInduction.Source.{t,v,k,i,0,0,o,a,w,0} M D C O A Y b)

#check MixedSegmentTailStatement
end Langlands.Endoscopy.CoTempered
