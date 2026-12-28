import Langlands.Endoscopy.CoTempered.StarPairSeries
import Langlands.Endoscopy.CoTempered.StarTableEmbedding
import Langlands.Endoscopy.CoTempered.StarJacquetAction

/-! # Iterating the normalized induction of the shortened segment -/

noncomputable section
set_option maxHeartbeats 2400000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open scoped Classical
universe t v k i g r o w u
namespace MixedShortInduction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (I : Module.End ℕ (TableIrr B →₀ ℕ)) (n : ℕ)

/-- A sequence of actual inductions, each using the same column operator
and linear rank. The empty segment can be repeated by the identity. -/
inductive Run : ℕ → B.C.G → B.C.G → Type (max t v k i (g+1) (r+1) o w u) where
  | nil (H) : Run 0 H H
  | trivial (l H) (rank : n = 0) (empty : I = LinearMap.id) : Run l H H
  | step {l H M G} (prev : Run l H M) (L : TableLevi B E G M n) (levi : D.levi G n M = some L)
      (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
      (columns : ∀ b : B.S.Irr M, StarConstituents (L.induced S b)
        (I (Finsupp.single (tableFiber B M b) 1))) : Run (l+1) H G

variable {D I n} {l : ℕ} {H G : B.C.G}

/-- Nested normalized induction along the indicated sequence. -/
def Run.induce (R : Run D I n l H G) :
    SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X →
    SmoothRep.{0,g,max g r} ℂ (B.Y.group G).X := by
  induction R with
  | nil _ => exact id
  | trivial _ _ _ _ => exact id
  | step prev L _ S _ ih => exact fun X => L.induceTensor S (ih X)

/-- Support group, preservation of injections and realization of a singleton. -/
structure Laws (R : Run D I n l H G) : Prop where
  family : (B.index H).SameFamily (B.index G)
  degree : (B.index G).degree = (B.index H).degree + l * (2 * n)
  transport : ∀ {X Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X}
    (j : X.representation.IntertwiningMap Y.representation), Function.Injective j →
    ∃ f : (R.induce X).representation.IntertwiningMap (R.induce Y).representation, Function.Injective f
  realize : ∀ q z, (I ^ l) (Finsupp.single (tableFiber B H q) 1) =
    Finsupp.single (tableFiber B G z) 1 → Nonempty (((B.Y.group G).model z).representation.Equiv
      (R.induce ((B.Y.group H).model q)).representation)
end MixedShortInduction
open MixedShortInduction

/-- The interior columns of a paired segment supply arbitrarily many
successive inductions. Every such sequence realizes the singleton outputs. -/
def MixedShortInductionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)), D.Tower → (∀ v, I v = 0 → v = 0) →
    (∀ (b : W) (d : ℕ) (A U Z : Module.End ℕ (TableIrr B →₀ ℕ)),
      D.PairSeries b d A U Z I → ∀ (l : ℕ) (H : B.C.G),
        ∃ G, Nonempty (Run D I (D.rank b * (d-2)) l H G)) ∧
    ∀ {n l : ℕ} {H G : B.C.G} (R : Run D I n l H G), Laws R

end Langlands.Endoscopy.CoTempered
