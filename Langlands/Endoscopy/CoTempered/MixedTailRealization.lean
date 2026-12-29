import Langlands.Endoscopy.CoTempered.MixedSegmentTail

/-! # One pair of presentations for all shortened routes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet GeneralLinear
open AllFieldBZ MixedEndpoint
open scoped Classical
universe t v k i o w a s
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800

/-- A full paired presentation at one stripped occurrence and the standard
family at one shortened occurrence supply models for all linked routes. -/
def MixedTailRealizationStatement : Prop :=
  MixedSegmentTailStatement.{t,v,k,i,o,w,a} →
  MixedCutProjectionStatement.{t,v,k,i,0,o} → MixedLinearCutStatement →
  MixedBlockExchangeStatement.{t,v,k,i,0,0,o,w,0} → MixedTwoStagesStatement.{t,v,k,i,0,0,o,0} →
  MixedNestedExchangeStatement → StarPresentationCountsStatement.{t,v,k,i,0,0,o,a,w,0} →
  MixedTailInductionStatement.{t,v,k,i,0,0,o,a,w,0} →
  MixedPairResidualStatement.{t,v,k,i,0,0,o,a,w,0} →
  MixedShortExchangeStatement.{t,v,k,i,0,0,o,w,0} →
  StarPairMultiplicityStatement.{t,v,k,i,0,0,o,a,w} →
  MixedEndpointStagesStatement.{t,v,k,i,0,0,o,0} →
  MixedNegativeStatement.{t,v,k,i,0,0,o,0,w} →
  MixedShortInductionStatement.{t,v,k,i,0,0,o,w,0} →
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
      {B : PacketTable.{t,v,k,i,0,0,o} K} {W : Type w} [DecidableEq W]
      {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (M : JacquetTable B W)
      (D : TableJacquetData B F.Carrier W) {J : PacketTable.Transfers.{t,v,k,i,0,0,o,a} B}
      (O : J.Operators) (Ω : MixedTail.Scope M.spectrum) (G : Index (Quadratic V))
      (I : Module.End ℕ (TableIrr B →₀ ℕ)) (Z : InitialBounded.Segment Ω.spectrum C.ρ C.d)
      (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier))
      (U : MixedSegmentTail.Line C T D Z.A Z.B Y)
      {α : GeneralLinear (D.rank C.ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank C.ρ) F.Carrier},
      MixedComponentSelectionTable.System.{0,0,i,o,w,t,v,k,0,s} M D Ω G →
      D.Tower → D.SupportGeometry C.ρ α → MixedSegmentTail.Charts C T D U.U →
      ∀ b τ : TableOcc B, Ω.mem b → φ = b.param M.L + Multiset.replicate C.m (C.ρ,C.d) →
      Ω.mem τ → τ.param M.L = C.afterEven →
      MixedSegmentTail.Presentation C T D Z.A Z.B Y M O U b →
      MixedTailInduction.Target.{t,v,k,i,0,0,o,w,0} M D C Y τ I →
      ∀ (l : ℕ) (z b' τ' : TableOcc B), Ω.mem b' → Ω.mem τ' →
        φ = b'.param M.L + Multiset.replicate C.m (C.ρ,C.d) →
        atom z.code ≤ Z.A (atom b'.code) →
        (Z.B ^ l) (atom b'.code) = atom τ'.code → τ'.param M.L = C.afterEven →
        ∃ S : MixedTailModels.Standard M D C τ' I, Nonempty (MixedTailModels.Induction S z Z.B l)

#check MixedTailRealizationStatement
end Langlands.Endoscopy.CoTempered
