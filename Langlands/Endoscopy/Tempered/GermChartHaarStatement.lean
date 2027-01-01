import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Endoscopy.Tempered.ExponentialHaarStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport

/-! # Simultaneous Haar choices in two charts of a character expansion -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace Filter

universe g h i v o k u

set_option maxHeartbeats 2000000 in
/-- Rescale the group measure to match the self-dual measure in exponential
coordinates. With this change of measures the regular and lower coefficients
are both multiplied by the ratio of the two scale factors. -/
def GermChartHaarStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace F Z] [FiniteDimensional F Z]
    [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z]
    {R : Type u} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R]
    (j : Z →L[F] R) (ρ : H →* R) (b : G ≃ₜ* H) (L : A.Y ≃L[F] Z)
    (e : OpenPartialHomeomorph Z H) (β : LinearMap.BilinForm F Z),
    Topology.IsEmbedding j → 0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, ρ (e z) = exp (j z)) →
    (∀ᶠ y in 𝓝 (0 : A.Y), b (A.e y) = e (L y)) → (∀ y z, A.β y z = β (L y) (L z)) →
    ∃ (c d : ℝ≥0) (_ : 0 < c) (_ : 0 < d) (_ : (c • μ).IsHaarMeasure)
      (_ : (c • μ).IsMulRightInvariant) (ν : AdditiveHaarMeasure A.Y),
      let D : CharacterGerm.{i,0,o,k} I A.Y O :=
        { A.D with coeff := fun a r => ((c : ℂ) / (d : ℂ)) * A.D.coeff a r,
                   lowerCoeff := fun a r => ((c : ℂ) / (d : ℂ)) * A.D.lowerCoeff a r }
      ν.measure = d • A.dY.measure ∧ ν.measure = pairingSelfDualMeasure ψ A.β ∧
      ν.measure.map L = pairingSelfDualMeasure ψ β ∧
      D.AtOne (c • μ) π A.e (pairingFourierSB ψ A.symm A.nondeg ν) ∧
      (∀ x : A.Y, ∀ T : Distribution A.Y, QuotientOrbital μ x T → QuotientOrbital (c • μ) x T) ∧
      (∃ V ∈ 𝓝 (0 : Z), V ⊆ e.source ∧ ∀ U ⊆ V, IsOpen U → IsCompact U →
        ((c • μ).map b).real (e '' U) = (pairingSelfDualMeasure ψ β).real U ∧
        ∀ h : H, ((c • μ).map b).real ((fun z => h * e z * h⁻¹) '' U) =
          (pairingSelfDualMeasure ψ β).real U) ∧
      ∃ V ∈ 𝓝 (0 : A.Y), V ⊆ A.e.source ∧ ∀ U ⊆ V, IsOpen U → IsCompact U →
        ∀ g : G, (c • μ).real ((fun y => g * A.e y * g⁻¹) '' U) = ν.measure.real U

end Langlands.Endoscopy.Tempered
