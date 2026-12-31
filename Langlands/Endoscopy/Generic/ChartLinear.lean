import Langlands.Endoscopy.Generic.TailCosets
import Langlands.Endoscopy.Generic.TwistedIsolation
import Langlands.Endoscopy.Tempered.CycleDescentStatement
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Eventual linearity of orbital comparisons on contracting charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter TraceFormula QuotientIntegration BaseChange
open scoped _root_.Topology
universe g h x f i r

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The weighted orbital sum is a distribution on group tests. Its
pullback by a contracting chart followed by any fixed linear lift is
eventually linear, with the threshold uniform over all indices. -/
def ChartLinearStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (θ : G ≃ₜ* G) {I : Type i} (T : TwistedTransferDatum.{g,i,r} G θ.toMulEquiv.toMonoidHom I)
    {μ : Measure G}, T.IsNormalized μ → (∀ i j, IsClosed (TwistedOrbit θ (T.rep i j))) →
    let Z := fun (i : I) (f : SchwartzBruhat G) =>
      ∑ j, T.factor i (T.rep i j) * twistedOrbitalIntegral θ.toMulEquiv.toMonoidHom
        (T.rep i j) (T.quotientMeasure (T.rep i j)) f
    (∃ D : I → Distribution G, ∀ i f, D i f = Z i f) ∧
    ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
      [TopologicalSpace X] [IsModuleTopology F X] {H : Type h} [TopologicalSpace H] [T2Space H]
      (e : OpenPartialHomeomorph X H) (L : SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (d : ℕ) (t : ℕ → Fˣ), 0 ∈ e.source → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
      EventuallyLinear (fun n i x => Z i (L (chartTransport e (regularDilation d (t n) x))))

end Langlands.Endoscopy.Generic
