import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.NormalizeFrameStatement
import Mathlib.FieldTheory.Separable

/-! # Self-dual normalization of a row with separable representatives -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open NormedSpace MeasureTheory Weighted HarmonicAnalysis MulAction
open LinearMap (BilinForm)
open scoped NNReal

universe f g v i o k

/-- A separable annihilator implies nonvanishing on the quotient by the
centralizer. The self-dual normalization preserves the row and all its
regular slice identities. -/
def SeparableRowStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    (A : OrbitRow μ Y) (ι : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y),
    letI : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
    let X := fun j => (A.term j).x
    Topology.IsEmbedding ι → 0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, ρ (e z) = exp (ι z)) →
    (∀ j, ∀ g : G, ι (g • X j) = ρ g * ι (X j) * ρ g⁻¹) →
    (∀ j z, ι (d (X j) z) = ι (X j) * ι z - ι z * ι (X j)) →
    β.IsSymm → β.Nondegenerate → (∀ j z y, β z (d (X j) y) = -β (d (X j) z) y) →
    (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (ι (X j)) p = 0) →
    (∀ j, detModuloKernel (d (X j)) ≠ 0) ∧
    ∃ (a : Fin A.count → ℝ≥0) (U : Fin A.count → OrbitTerm μ Y),
      (∀ j, let T := A.term j
            letI := T.space
            a j ≠ 0 ∧ T.SelfDualMass ψ β e (d (X j)) (a j : ℂ) ∧
            (U j).x = X j ∧ (U j).SelfDualMass ψ β e (d (X j)) 1 ∧
            (U j).quotientMeasure = ⟨stabilizer G T.x, T.space, a j • T.ν⟩ ∧
            (U j).weight = T.weight / (a j : ℂ) ∧
            (U j).integral = (a j : ℂ) • T.integral) ∧
      (OrbitRow.mk A.count U).value = A.value ∧
      ∀ {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I Y O) (s : Fˣ) (Δ : O → ℂ),
        (OrbitRow.mk A.count U).RegularSlices D s Δ ↔ A.RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
