import Langlands.Endoscopy.CoTempered.TableJacquet
import Langlands.Endoscopy.Packet.CuspidalDerivative
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport

/-! # Lifting a nonzero Jacquet entry through normalized induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear MixedProductTensor
universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
  {W : Type w} {H H' : B.C.G} {n : ℕ}

/-- Normalized induction from the tensor on the specified table Levi. -/
def TableLevi.induced (L : TableLevi B E H H' n)
    (ρ : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') :
    SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  (normalizedInductionFunctor L.decomp L.closed).obj
    (SmoothRep.pullback L.equiv (externalObj (ρ, (B.Y.group H').model τ)))

/-- Conditions on the unipotent radical and on the normalized Jacquet modules
of the actual irreducible models. -/
def TableLevi.LiftConditions (L : TableLevi B E H H' n) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  IsUnimodularModulus L.U L.closed ∧ ∀ π : B.S.Irr H,
    IsAdmissible ((jacquetFunctor L.decomp L.closed).obj ((B.Y.group H).model π)).representation

namespace TableJacquetData
variable (D : TableJacquetData B E W)

/-- The coefficient from the smaller group label `q` to the larger group label `p`. -/
def InductionCount (ρ : W) (d : ℕ) (q p : TableIrr B) (m : ℕ) : Prop :=
  match D.levi p.1 (D.rank ρ) q.1 with
  | none => m = 0
  | some L => HasJordanHolderMultiplicity (L.induced (D.seg ρ d) q.2).obj
      ((B.Y.group p.1).model p.2).obj m

/-- Actual induction counts for one given cuspidal twist. -/
def ActualInduction (ρ : W) (d : ℕ) (I : Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ q p, D.InductionCount ρ d q p (I (Finsupp.single q 1) p)

end TableJacquetData

/-- The lifting clause of `CuspidalDerivative` for operators counting actual
normalized Jacquet and induction multiplicities at the same parabolics. -/
def StarTableLiftStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ),
      0 < D.rank ρ → (D.seg ρ d).IsIrreducible → IsSupercuspidal (D.seg ρ d).representation →
      (∀ H H' L, D.levi H (D.rank ρ) H' = some L → L.LiftConditions) →
      ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
        D.Actual jac → D.ActualInduction ρ d I →
        ∀ p, jac ρ d (Finsupp.single p 1) ≠ 0 → ∃ q,
          Finsupp.single q 1 ≤ jac ρ d (Finsupp.single p 1) ∧
          Finsupp.single p 1 ≤ I (Finsupp.single q 1)

end Langlands.Endoscopy.CoTempered
