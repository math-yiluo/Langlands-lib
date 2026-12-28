import Langlands.Endoscopy.CoTempered.MixedTailModels
import Langlands.Endoscopy.CoTempered.MixedPairResidual
import Langlands.Endoscopy.CoTempered.MixedShortExchange

/-! # Realizing the negative induction of the shortened tail -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable
open MixedTableScope GeneralLinear
open scoped Classical
universe t v k i g r o a w u
set_option maxHeartbeats 2400000
namespace MixedTailInduction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (D : TableJacquetData B E W) (C : StarChain φ p)
    {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
    (A : Module.End ℕ (TableIrr B →₀ ℕ))
    (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))

/-- A full presentation over the stripped member, with its linear
projection to the endpoint and the negative segment. -/
structure Source (b : TableOcc B) where
  x : Key K
  pres : B.Presentation x
  compatible : O.Compatible x
  data : StarPairShortening.Data O T.L A (Multiset.replicate 2 (C.ρ,C.d)) pres
  j : (B.packet pres.residual).Occ
  input : b.code = tableFiber B (B.P pres.residual).group ((B.packet pres.residual).label j)
  small : B.C.G
  P : TableLevi B E (B.P x).group small (D.rank C.ρ)
  Q : TableLevi B E small (B.P pres.residual).group (D.rank C.ρ * (C.d-1))
  first : D.levi (B.P x).group (D.rank C.ρ) small = some P
  second : D.levi small (D.rank C.ρ * (C.d-1)) (B.P pres.residual).group = some Q
  compact : CompactSpace (Induction.LeftQuotient Q.P)
  projection : MixedEndpointStages.Projection P Q (D.seg C.ρ C.d) Y
    (O.model pres) (O.linear.product pres)

/-- The positive standard family at the shortened parameter, with the
MVW exchange for the actual negative induction on the same packet. -/
structure Target (τ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ)) where
  y : Key K
  Q : TableLevi B E (B.P y).group (B.P τ.key).group (D.rank C.ρ * (C.d-1))
  listed : D.levi (B.P y).group (D.rank C.ρ * (C.d-1)) (B.P τ.key).group = some Q
  fiber : Fiber T.L τ.key
  F : MixedHead.Family B τ.key y
  agrees : Agrees (T := T) fiber F I
  infinitesimal : TableIrr B → Multiset (W × ℤ × ℕ)
  read : ∀ ξ : TableOcc B, infinitesimal ξ.code = initialStrings (ξ.param T.L)
  lengths : ∀ (ξ : TableOcc B) c n, (c,n) ∈ ξ.param T.L → 0 < n
  weights : ∀ (j : (B.packet τ.key).Occ) (π : B.S.Irr (B.P y).group),
    (F.standard j).factors π.val ≠ 0 → infinitesimal (tableFiber B (B.P y).group π) =
      initialStrings (τ.param T.L) + initialStrings {(C.ρ,C.d)} + initialStrings {(C.ρ,C.d-2)}
  covered : ∀ (j : (B.packet τ.key).Occ) (π : B.S.Irr (B.P y).group),
    (F.standard j).factors π.val ≠ 0 → (B.group y).Tempered π →
      ∃ ξ : TableOcc B, ξ.code = tableFiber B (B.P y).group π
  θ : (B.group y).X ≃ₜ* (B.group y).X
  mvw : ∀ j, MVWExchange θ (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} Q Y
    ((B.group τ.key).model ((B.packet τ.key).label j))) (F.standard j)
end MixedTailInduction

/-- Construct the two models needed at a linked pair of predecessors. -/
def MixedTailInductionStatement : Prop :=
  MixedPairResidualStatement.{t,v,k,i,g,r,o,a,w,u} →
  MixedShortExchangeStatement.{t,v,k,i,g,max u r,o,w,u} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  MixedEndpointStagesStatement.{t,v,k,i,g,r,o,u} →
  MixedNegativeStatement.{t,v,k,i,g,max u r,o,u,w} →
  MixedShortInductionStatement.{t,v,k,i,g,max u r,o,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (P : LocalFieldData E),
    letI := P.topology
    ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (T : JacquetTable B W) (D : TableJacquetData B E W) (C : StarChain φ p)
      {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
      (A I R : Module.End ℕ (TableIrr B →₀ ℕ))
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))
      {α : GeneralLinear (D.rank C.ρ) E ≃ₜ* GeneralLinear (D.rank C.ρ) E},
      D.Tower → D.Actual T.jac → D.SupportGeometry C.ρ α → (D.seg C.ρ C.d).IsIrreducible →
      (∀ v, R v = 0 → v = 0) →
      MixedShortExchange.Step.{t,v,k,i,g,max u r,o,w,u} D R (D.rank C.ρ * (C.d-2)) Y →
      ∀ (l : ℕ) (s b τ : TableOcc B), atom s.code ≤ A (atom b.code) →
      (R ^ l) (atom b.code) = atom τ.code →
      MixedTailInduction.Source.{t,v,k,i,g,r,o,a,w,u} T D C O A Y b →
      MixedTailInduction.Target.{t,v,k,i,g,r,o,w,u} T D C Y τ I →
      ∃ S : MixedTailModels.Standard T D C τ I, Nonempty (MixedTailModels.Induction S s R l)

#check MixedTailInductionStatement
end Langlands.Endoscopy.CoTempered
