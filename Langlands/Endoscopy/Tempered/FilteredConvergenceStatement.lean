import Langlands.Endoscopy.Tempered.WeightedOrbitConvergenceStatement
import Langlands.Endoscopy.Tempered.FilteredDensityStatement
import Langlands.Endoscopy.Tempered.SubalgebraChartStatement

/-! # Convergence on a filtered matrix orbit -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

/-- An exponential chart, a cocompact filtration stabilizer, infinitesimal
surjectivity and a relative density suffice for orbital convergence. -/
def FilteredConvergenceStatement : Prop :=
  ∀ {F ι : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι F)ˣ) [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : Submodule F (Matrix ι ι F))
    [MulAction G L] (e : OpenPartialHomeomorph L G),
    (∀ (g : G) (z : L), (g • z).val = g.val.val * z.val * (g.val⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
    ∀ (W : ℤ → Submodule F (ι → F)) (P : Subgroup G) [CompactSpace (LeftQuotient P)],
    (∀ g : G, g ∈ P ↔ g.val.val ∈ weightMaps W 0) →
    let R := weightStep W L
    ∀ x : R 2,
    (∀ z : R 2, ∃ y : R 0, x.val.val * y.val.val - y.val.val * x.val.val = z.val.val) →
    HasConjugationDensity (R (-1)) (R 0) (R 2) x →
    let H := stabilizer G x.val
    ∀ [MeasurableSpace L] [BorelSpace L] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat L, Integrable (orbitFunction G x.val f) ν) ∧
      ∃ D : Distribution L, ∀ f : SchwartzBruhat L, D f = orbitalIntegral G x.val ν f

end Langlands.Endoscopy.Tempered
