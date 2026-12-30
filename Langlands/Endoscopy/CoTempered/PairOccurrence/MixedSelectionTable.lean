import Langlands.Endoscopy.CoTempered.MixedSelectionTable
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedBounded

/-! # The Jacquet selection table for full pair occurrences -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairOccurrence
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection
open scoped Classical
universe u g r i o w t v k a l h f s
namespace MixedSelectionTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E]
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V))

/-- The bounded lines for a given source parameter, with a common full
positive induction `I` before restriction of the table inputs. -/
structure Segment {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (σ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ)) where
  Y : InitialBounded.Segment A.spectrum C.ρ C.d
  simple : ∀ b, Y.weight (A.spectrum.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap →
    ∀ z, Y.B (atom (A.spectrum.code b)) z ≤ 1
  /-- For the two singleton powers, require a model only if the two-copy
  member occurs in the full pair induction `Y.A` from the stripped member. -/
  models : PairOccurrence.MixedBounded.Models T H A C σ I Y
  higher : ∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
    (∃ J, CuspidalDerivative (T.jac C.ρ e) J) ∧ ∀ v, T.jac C.ρ e (I v) = I (T.jac C.ρ e v)

end MixedSelectionTable
open Langlands.Endoscopy.CoTempered.MixedSelectionTable (Diagrams Result)

set_option maxHeartbeats 1800000 in
/-- Construct the selection input. The same segment comparison supplies the
enlarged predecessor on any other indicated source in this family. -/
def MixedSelectionTableStatement : Prop :=
  MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s} → MixedProjectionStatement.{t,v,k,i,g,r,o,w,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E]
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
    MixedSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G →
    (∀ {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (σ : TableOcc B),
      A.mem σ → σ.param T.L = φ → C.CaseC → PairOccurrence.MixedSelectionTable.Segment T H A C σ I →
      Nonempty (MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
        T.spectrum C σ (cut (keep (B := B) G) I))) ∧
    ∀ {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
      {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
      {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
      {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
      {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
      (D : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h} T G c C dual hρ hg x y z d I),
      C.CaseC → PairOccurrence.MixedSelectionTable.Segment T H A C D.swap.occ I → Nonempty (Result A D)

#check MixedSelectionTableStatement
end Langlands.Endoscopy.CoTempered.PairOccurrence
