import Langlands.Endoscopy.CoTempered.MixedLeviDual
import Langlands.Endoscopy.CoTempered.MixedTailInduction
import Langlands.Endoscopy.CoTempered.StarInducedColumns
import Langlands.Endoscopy.CoTempered.JacquetLambda

/-! # The standard family at the shortened parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable
open MixedTableScope GeneralLinear JacquetGamma JacquetLambda
open scoped Classical
universe t v k i g r o w u
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200
namespace MixedTailTarget

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (M : JacquetTable B W) (D : TableJacquetData B E W) (C : StarChain φ p)
    (τ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ))
    (X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))

/-- Positive induction at the chosen Levi, together with the infinitesimal
support rule for its columns and tempered coverage at the resulting weights. -/
structure Positive where
  y : Key K
  Q : TableLevi B E (B.P y).group (B.P τ.key).group (D.rank C.ρ * (C.d-1))
  listed : D.levi (B.P y).group (D.rank C.ρ * (C.d-1)) (B.P τ.key).group = some Q
  fiber : Fiber M.L τ.key
  F : MixedHead.Family B τ.key y
  columns : TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D X I
  standard : ∀ j, Nonempty ((F.standard j).rep.representation.Equiv
    (TableLevi.induced.{t,v,k,i,g,max u r,o,u} Q X ((B.packet τ.key).label j)).representation)
  value : TableIrr B → Multiset (W × ℤ × ℕ)
  read : ∀ ξ : TableOcc B, value ξ.code = initialStrings (ξ.param M.L)
  lengths : ∀ (ξ : TableOcc B) c n, (c,n) ∈ ξ.param M.L → 0 < n
  add : ∀ (q : B.S.Irr (B.P τ.key).group) (z : TableIrr B),
    I (atom (tableFiber B (B.P τ.key).group q)) z ≠ 0 →
    value z = value (tableFiber B (B.P τ.key).group q) + (twists C.ρ 1 (C.d-1)).bind expand
  tempered : ∀ π : B.S.Irr (B.P y).group, (B.group y).Tempered π →
    value (tableFiber B (B.P y).group π) =
      initialStrings (τ.param M.L + {(C.ρ,C.d)} + JacquetBlocks.added C.ρ C.d 1) →
    ∃ ξ : TableOcc B, ξ.code = tableFiber B (B.P y).group π

end MixedTailTarget

/-- Derive the target from the actual positive columns and duality on
irreducibles and the general linear inducing representation. -/
def MixedTailTargetStatement : Prop :=
  MixedLeviDualStatement.{t,v,k,i,g,r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (M : JacquetTable B W) (D : TableJacquetData B E W) (C : StarChain φ p)
      (τ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))
      (P : MixedTailTarget.Positive.{t,v,k,i,g,r,o,w,u} M D C τ I X)
      (θ : (B.group P.y).X ≃ₜ* (B.group P.y).X)
      (α : GeneralLinear (D.rank C.ρ * (C.d-1)) E ≃ₜ* GeneralLinear (D.rank C.ρ * (C.d-1)) E)
      (β : (B.group τ.key).X ≃ₜ* (B.group τ.key).X),
      MixedLeviDual.Geometry P.Q θ α β →
      IsAdmissible Y.representation → MixedLeviDual.LinearExchange T α Y X →
      (∀ z : B.S.Irr (B.P P.y).group, Nonempty
        ((twistedDual θ ((B.group P.y).model z)).Equiv ((B.group P.y).model z).representation)) →
      (∀ z : B.S.Irr (B.P τ.key).group, Nonempty
        ((twistedDual β ((B.group τ.key).model z)).Equiv ((B.group τ.key).model z).representation)) →
      Agrees (T := M) P.fiber P.F I ∧
      Nonempty (MixedTailInduction.Target.{t,v,k,i,g,r,o,w,u} M D C Y τ I)

#check MixedTailTargetStatement
end Langlands.Endoscopy.CoTempered
