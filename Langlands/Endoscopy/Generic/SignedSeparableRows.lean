import Langlands.Endoscopy.Generic.SignedTrace
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Mathlib.FieldTheory.Separable

/-! # Quotient orbital rows covering separable signed fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory MulAction
universe h

/-- A separable characteristic polynomial fiber admits a finite row of closed
orbits with compatible quotient measures, one term per rational orbit. -/
def SignedSeparableRowsStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E),
    Topology.IsEmbedding ι → (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    ∀ v : T, (i v).charpoly.Separable → ∃ A : OrbitRow ν T,
      let X := fun j => (A.term j).x
      0 < A.count ∧ (∀ j, (A.term j).weight = 1 ∧ IsClosed (orbit H (X j))) ∧
      (∀ j l, X j ∈ orbit H (X l) → j = l) ∧
      (∀ y, (i y).charpoly = (i v).charpoly ↔ ∃ j, y ∈ orbit H (X j)) ∧
      (∀ y, (∃ P : GeneralLinear n E, i y = P.val * i v * (P⁻¹).val) ↔ ∃ j, y ∈ orbit H (X j))

end Langlands.Endoscopy.Generic
