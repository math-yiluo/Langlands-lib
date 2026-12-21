import Langlands.Endoscopy.Tempered.WeightedOrbitConvergenceStatement
import Langlands.Endoscopy.Tempered.WeightFiltrationStatement
import Langlands.Endoscopy.Tempered.SubalgebraChartStatement

/-! # Filtered orbital integrals over an extension -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

/-- An exponential chart, a cocompact filtration stabilizer, filtration
duality and commutator lifting suffice for orbital convergence. -/
def RelativeConvergenceStatement : Prop :=
  ∀ {F E ι : Type} [NontriviallyNormedField F] [CharZero F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    [IsUltrametricDist E] [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : Submodule F (Matrix ι ι E))
    [MulAction G L] (e : OpenPartialHomeomorph L G),
    (∀ (g : G) (z : L), (g • z).val = g.val.val * z.val * (g.val⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
    ∀ (W : ℤ → Submodule E (ι → E)) (P : Subgroup G) [CompactSpace (LeftQuotient P)],
    (∀ g : G, g ∈ P ↔ g.val.val ∈ weightMaps W 0) →
    ∀ t : E →ₗ[F] F, Continuous t → (∀ z ∈ L, ∀ y ∈ L, z * y - y * z ∈ L) →
    (∀ k : ℤ, ∀ z ∈ L, z ∈ weightMaps W k ↔
      ∀ y ∈ L, y ∈ weightMaps W (1 - k) → t (z * y).trace = 0) →
    ∀ x : L, x.val ∈ weightMaps W 2 →
    (∀ k : ℤ, 0 < k → ∀ z ∈ L, z ∈ weightMaps W k →
      ∃ y ∈ L, y ∈ weightMaps W (k - 2) ∧ x.val * y - y * x.val = z) →
    let H := stabilizer G x
    ∀ [MeasurableSpace L] [BorelSpace L] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat L, Integrable (orbitFunction G x f) ν) ∧
      ∃ D : Distribution L, ∀ f : SchwartzBruhat L, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.Tempered
