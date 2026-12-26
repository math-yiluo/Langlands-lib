import Langlands.Endoscopy.CoTempered.InitialPackets

/-! # Induction at actual packet keys on a cuspidal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet Multiset GeneralLinear
open Finsupp (single)
open scoped Classical
universe t v k i g r o w u
set_option maxHeartbeats 1800000

namespace InitialTableLine
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}

/-- The occurrences above a single key, with the given witnesses of
   temperedness and good parity. -/
def atKey (x : TableOcc B) (j : (B.packet x.key).Occ) : TableOcc B := {x with occ := j}

/-- The parameter change and the weighted induction identity between two
actual packets. The component map respects matching block labels. -/
def Addition (T : JacquetTable B W) (Q : InitialTower.System J) (b : W)
    (x y : TableOcc B) : Prop :=
  J.levi y.code.1 (J.rank b) x.code.1 ≠ none ∧
  y.param T.L = x.param T.L + replicate 2 (b,1) ∧
  ∃ q : (B.P x.key).family.Full →+ (B.P y.key).family.Full,
    (∀ j k, T.L.label x.key j = T.L.label y.key k →
      q ((B.P x.key).family.gen j) = (B.P y.key).family.gen k) ∧
    ∀ c, ∑ j, (B.packet x.key).pairing j c •
        DerivativeRank.toComplex (Q.A b (single (atKey x j).code 1)) =
      ∑ k, (B.packet y.key).pairing k (q c) • single (atKey y k).code (1 : ℂ)

/-- The input on one cuspidal line uses packet identities at actual
keys, with the source and target ranges taken separately. -/
structure Inputs (T : JacquetTable B W) (Q : InitialTower.System J) (b : W) : Prop where
  labels : ∀ x : TableOcc B, ∀ j k, T.L.label x.key j = T.L.label x.key k ↔
    (B.P x.key).block j = (B.P x.key).block k
  pairing : ∀ x : TableOcc B, B.PairingBijection x.key
  present : ∀ x : TableOcc B, (b,1) ∈ x.param T.L → Q.useAt b x.key.G
  raise : ∀ x : TableOcc B, Q.useAt b x.key.G → x.key.G.degree + 2 * J.rank b ≤ Q.cap →
    ∃ y, Addition T Q b x y
  lower : ∀ y : TableOcc B, Q.useAt b y.key.G → replicate 2 (b,1) ≤ y.param T.L →
    ∃ x, Addition T Q b x y
  recognize : ∀ x : TableOcc B, Q.useAt b x.key.G → ∀ q : TableIrr B,
    single q 1 ≤ T.jac b 1 (single x.code 1) → ∃ t : TableOcc B, t.code = q
  unitary : ∀ x : TableOcc B, Q.useAt b x.key.G → x.key.G.degree + 2 * J.rank b ≤ Q.cap →
    ∀ H L, J.levi H (J.rank b) x.code.1 = some L →
      IsUnitarizable (L.induced (J.seg b 1) x.code.2).representation

end InitialTableLine

/-- The full comparison and the isolated pair from the same packet data. -/
def InitialTableLineStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (F : LocalFieldData E),
    letI := F.topology
    ∀ {W : Type w} [DecidableEq W] {J : TableJacquetData B E W}
      (T : JacquetTable B W) (Q : InitialTower.System J) (b : W)
      (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (J.rank b) E))
      (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
      (∀ x : TableOcc B, x.key.G.degree ≤ Q.cap) →
      J.Actual N → N b 1 = T.jac b 1 → J.ActualInduction b 1 (Q.A b) →
      J.FiniteInduction b 1 → 0 < J.rank b → (J.seg b 1).IsIrreducible →
      IsSupercuspidal (J.seg b 1).representation →
      R.IsIrreducible → Nonempty (R.representation.Equiv (J.seg b 1).representation) →
      J.ZeroSeries b R → (∀ H H' L, J.levi H (J.rank b) H' = some L → L.LiftConditions) →
      InitialTableLine.Inputs T Q b →
      InitialCut.Line.{w,t,v,k,i,g,r,o,i,o,o} T b (InitialTower.data Q b)

end Langlands.Endoscopy.CoTempered
