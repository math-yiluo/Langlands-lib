import Langlands.Endoscopy.CoTempered.InitialRoute
import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement
import Langlands.Endoscopy.CoTempered.JacquetRun

/-! # Reflected Jacquet operators and the action on induction columns -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear ECR AubertLevi
open scoped Classical
universe t v k i g r o w u
set_option maxHeartbeats 3000000

namespace InitialAction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {W : Type w} {E : Type u} [Field E]
    [TopologicalSpace E] (J : TableJacquetData B E W)
    (φ : ∀ b, GeneralLinear (J.rank b) E ≃ₜ* GeneralLinear (J.rank b) E)

/-- Use the same parabolics, with the GL representation pulled back by the given action. -/
def reflected : TableJacquetData B E W where
  levi := J.levi
  rank := J.rank
  seg b d := SmoothRep.pullback (φ b) (J.seg b d)

/-- For connected entries use rational coordinates. For a proper distinguished subgroup
retain the two comparisons on the actual composition multiplicities. -/
def Entries (δ : B.Duality) : Prop :=
  ∀ (b : W) (H H' : B.C.G) (P : TableLevi B E H H' (J.rank b)),
    J.levi H (J.rank b) H' = some P →
      InitialRoute.Connected δ P (φ b) ∨
      (((∃ x, x ∉ (B.Y.group H).identity) ∨ (∃ x, x ∉ (B.Y.group H').identity)) ∧
        ∀ d, InitialRoute.Compared δ P (φ b) (J.seg b d))

/-- Transport a whole operator along the permutation taking the original labels to dual labels. -/
def transport {X : Type*} (U : Equiv.Perm X) (A : Module.End ℕ (X →₀ ℕ)) : Module.End ℕ (X →₀ ℕ) :=
  (aubertAction U.symm).toLinearMap.comp (A.comp (aubertAction U).toLinearMap)
end InitialAction
open InitialAction

/-- The reflected operators compute actual Jacquet multiplicities at the opposite real
exponents. The same permutation commutes with the original induction columns. -/
def InitialActionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (J : TableJacquetData B E W) (S : JacquetTable B W) (δ : B.Duality)
      (U : Equiv.Perm (TableIrr B))
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n E) → Prop),
      let φ := fun b => dualAction (J.rank b) c hc hc'
      let N := fun b d => transport U (S.jac b d)
      JacquetHead.Action δ U → (∀ b, 0 < J.rank b) → J.SegAttached T att → J.Actual S.jac →
      Entries J φ δ →
      (reflected J φ).Actual N ∧
      (∀ b d, ∃ Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear (J.rank b) E),
        att b (J.rank b) Y ∧ Y.IsIrreducible ∧ IsSupercuspidal Y.representation ∧
        IsUnitarizable Y.representation ∧ IsDetTwist T (J.seg b d).representation
          Y.representation (((d : ℝ) - 1) / 2) ∧
        IsDetTwist T ((reflected J φ).seg b d).representation
          (SmoothRep.pullback (φ b) Y).representation (-(((d : ℝ) - 1) / 2))) ∧
      (∀ b, ∃ L : JacquetRun S b, L.U.symm = U.symm ∧ ∀ d, L.N d = N b d) ∧
      (∀ b d, AubertDerivative U (N b d) (S.jac b d)) ∧
      ∀ b d A, TableJacquetData.ActualInduction.{t,v,k,i,g,max (g+1) r,o,w,u} J b d A → AubertDerivative U A A

end Langlands.Endoscopy.CoTempered
