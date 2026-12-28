import Langlands.Endoscopy.CoTempered.MixedShortInduction

/-! # Moving a negative segment past the shortened inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear Finsupp
open MixedShortInduction
open scoped Classical
universe t v k i g r o w u

namespace MixedShortExchange
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (I : Module.End ℕ (TableIrr B →₀ ℕ)) (n : ℕ)
    {m : ℕ} (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear m E))

/-- The interior is empty, or one interior induction can be made on
both sides of the fixed linear factor, with an interchange isomorphism. -/
def Step : Prop :=
  (n = 0 ∧ I = LinearMap.id) ∨
  ∀ {G H : B.C.G} (Q : TableLevi B E H G m), D.levi H m G = some Q →
    ∃ G' H', ∃ (L : TableLevi B E G' G n) (L' : TableLevi B E H' H n)
      (Q' : TableLevi B E H' G' m) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)),
      D.levi G' n G = some L ∧ D.levi H' n H = some L' ∧ D.levi H' m G' = some Q' ∧
      (∀ b : B.S.Irr G, StarConstituents (L.induced S b) (I (single (tableFiber B G b) 1))) ∧
      (∀ b : B.S.Irr H, StarConstituents (L'.induced S b) (I (single (tableFiber B H b) 1))) ∧
      ∀ X : SmoothRep.{0,g,max g r} ℂ (B.Y.group G).X,
        Nonempty ((L'.induceTensor S (Q.induceTensor Y X)).representation.Equiv
          (Q'.induceTensor Y (L.induceTensor S X)).representation)
end MixedShortExchange

/-- At a singleton output, induction along the other side transports
the fixed negative induction to the corresponding induction of that output. -/
def MixedShortExchangeStatement : Prop :=
  MixedShortInductionStatement.{t,v,k,i,g,r,o,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (n : ℕ)
    {m : ℕ} (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear m E)),
    D.Tower → (∀ v, I v = 0 → v = 0) → MixedShortExchange.Step D I n Y →
    ∀ {G H G' H' : B.C.G} (Q : TableLevi B E H G m) (Q' : TableLevi B E H' G' m),
      D.levi H m G = some Q → D.levi H' m G' = some Q' →
      ∀ (l : ℕ) (b : B.S.Irr G) (τ : B.S.Irr G'),
      (I ^ l) (single (tableFiber B G b) 1) = single (tableFiber B G' τ) 1 →
      ∃ R : Run D I n l H H', Laws R ∧
        Nonempty ((R.induce (Q.induceTensor Y ((B.Y.group G).model b))).representation.Equiv
          (Q'.induceTensor Y ((B.Y.group G').model τ)).representation)

#check MixedShortExchangeStatement
end Langlands.Endoscopy.CoTempered
