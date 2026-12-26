import Langlands.Endoscopy.CoTempered.StarTableInduction
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # From the projected geometric lemma to the cuspidal derivative on the table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open scoped Classical
universe t v k i g r o w u

namespace TableJacquetData
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
  {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)

/-- Single-cuspidal projection of the geometric lemma for the Jacquet module
of the induced object. The entry of the original residual class occurs once
in addition to the contributions from the lower Jacquet module. -/
def ProjectedCount : Prop :=
  ∀ (H' : B.C.G) (τ : B.S.Irr H'), ∃ H L, D.levi H (D.rank ρ) H' = some L ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
    (L.induced (D.seg ρ d) τ).IsAdmissible ∧
    ∀ (σ : B.S.Irr H') (f : TableIrr B →₀ ℕ) (w : TableIrr B → ℕ),
      (∀ q, D.Count ρ d ⟨H',τ⟩ q (f q)) →
      (∀ q ∈ f.support, D.InductionCount ρ d q ⟨H',σ⟩ (w q)) →
      L.Multiplicity (L.induced (D.seg ρ d) τ) (D.seg ρ d) ((B.Y.group H').model σ)
        (Finsupp.linearCombination ℕ w f + Finsupp.single τ 1 σ)

end TableJacquetData

/-- Realize the inducing partner in the cuspidal derivative identity from
finite series, Frobenius conditions and the projected geometric lemma. -/
def StarTableCommutationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ),
      D.Tower → D.FiniteInduction ρ d → D.ProjectedCount ρ d →
      0 < D.rank ρ → (D.seg ρ d).IsIrreducible → IsSupercuspidal (D.seg ρ d).representation →
      (∀ H H' L, D.levi H (D.rank ρ) H' = some L → L.LiftConditions) →
      ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
        ∃ I, D.ActualInduction ρ d I ∧ CuspidalDerivative (jac ρ d) I

end Langlands.Endoscopy.CoTempered
