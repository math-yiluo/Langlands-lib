import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # Actual Jacquet operators on the direct sum of group fibers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical
universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w}

/-- Finite length for the actual normalized Jacquet module of each irreducible. -/
def TableLevi.FiniteSeries {H H' : B.C.G} {n : ℕ} (P : TableLevi B E H H' n) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  ∀ π : B.S.Irr H,
    let J := (normalizedJacquetFunctor P.U P.M P.closed P.decomp.levi_le_normalizer).obj
      ((B.Y.group H).model π)
    ∃ (l : ℕ) (s : ObjectRepFiltration J.obj l), s.HasSimpleFactors

/-- For each GL rank use the parabolic of the chosen Witt tower, if it exists. -/
structure TableJacquetData.Tower (D : TableJacquetData B E W) : Prop where
  unique : ∀ H m H₁ H₂, D.levi H m H₁ ≠ none → D.levi H m H₂ ≠ none → H₁ = H₂
  family : ∀ H m H', D.levi H m H' ≠ none → (B.index H).SameFamily (B.index H')
  degree : ∀ H m H', D.levi H m H' ≠ none →
    (B.index H).degree = (B.index H').degree + 2 * m

/-- Construct the operators from composition series. Each possible route of
successive Jacquet functors has a unique endpoint at its length. -/
def StarJacquetActionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W), D.Tower →
    (∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries) →
    (∀ ρ d, Nontrivial (D.seg ρ d)) →
    (∃ jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ), D.Actual jac) ∧
    (∀ H m H', D.levi H m H' ≠ none → (B.index H).SameFamily (B.index H') ∧
      (B.index H).degree % 2 = (B.index H').degree % 2) ∧
    ∀ ρ H n H', D.Reaches ρ H n H' →
      (B.index H).degree = (B.index H').degree + n * (2 * D.rank ρ) ∧
      ∀ M, D.Reaches ρ H n M → M = H'

end Langlands.Endoscopy.CoTempered
