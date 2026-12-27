import Langlands.Endoscopy.CoTempered.StarPairColumn
import Langlands.Endoscopy.CoTempered.StarTableEmbedding
import Langlands.Endoscopy.CoTempered.StarSupportDerivative

/-! # Bounded segment comparisons from packet induction and support geometry -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear AubertLevi ECR Finsupp
open StarPairColumn
open scoped Classical
universe t v k i g r o a w u

namespace StarPairSegment
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

/-- Availability of a realized presentation with the specified source on
all inputs whose enlarged parameter fits the bound. -/
def Sources (O : J.Operators) (M : TableLabels B W) (σ : TableOcc B)
    (weight : Multiset (W × ℕ) →+ ℕ) (cap : ℕ)
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ)) : Prop :=
  ∀ s : TableOcc B, InFamily σ s.key → weight (s.param M + extra) ≤ cap →
    ∃ x, ∃ C : Column O M A extra x, ∃ j, s = C.src.occ j

/-- Both copies can be removed by presenting the parameter of the target. -/
def Targets (O : J.Operators) (M : TableLabels B W) (σ : TableOcc B)
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) (ρ : W) (d : ℕ) [DecidableEq W] : Prop :=
  ∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) →
    ∃ x, ∃ C : Column O M A (Multiset.replicate 2 (ρ,d)) x, ∃ j, s = C.tgt.occ j

end StarPairSegment
open StarPairSegment

/-- The packet at count two maps into induction at the positive endpoint.
The residual inducing representation can itself be an induction. -/
def TableJacquetData.EndpointMaps {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
    (D : TableJacquetData B E W) (M : TableLabels B W) (σ : TableOcc B) (ρ : W) (d : ℕ) : Prop :=
  ∀ s : TableOcc B, InFamily σ s.key → (s.param M).count (ρ,d) = 2 →
    ∃ H', ∃ P : TableLevi B E s.code.1 H' (D.rank ρ), D.levi s.code.1 (D.rank ρ) H' = some P ∧
      ∃ (τ : SmoothRep.{0,g,max g r} ℂ (B.Y.group H').X)
        (f : ((B.Y.group s.code.1).model s.code.2).representation.IntertwiningMap
          (P.induceTensor (D.seg ρ d) τ).representation), f ≠ 0

/-- Assemble the segment over the family of an occurrence, retaining the
full derivative operators on the ambient irreducible classes. -/
def StarPairSegmentStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} [DecidableEq W] (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ → 2 ≤ d → D.Tower →
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (M : TableLabels B W) {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
      (O : J.Operators) (code : Function.Injective (TableOcc.code (B := B))) (σ : TableOcc B)
      (A L R I : Module.End ℕ (TableIrr B →₀ ℕ)),
    PairDerivative (jac ρ d) A L R I → (∀ q, I (single q 1) ≠ 0) →
    ∀ (weight : Multiset (W × ℕ) →+ ℕ) (cap : ℕ),
    (∀ s : TableOcc B, InFamily σ s.key → weight (s.param M) ≤ cap) →
    weight (JacquetBlocks.added ρ d 2) ≤ weight (Multiset.replicate 2 (ρ,d)) →
    Sources O M σ weight cap A (Multiset.replicate 2 (ρ,d)) →
    Sources O M σ weight cap I (JacquetBlocks.added ρ d 2) → Targets O M σ A ρ d →
    TableJacquetData.EndpointMaps.{t,v,k,i,g,max u r,o,w,u} D M σ ρ d →
    Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)

end Langlands.Endoscopy.CoTempered
