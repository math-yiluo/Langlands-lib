import Langlands.Endoscopy.CoTempered.RadicalCoordinates
import Langlands.HarmonicAnalysis.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Additive coordinates for the common radical measure -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General GenericIntertwining MeasureTheory HarmonicAnalysis HarmonicAnalysis.SmoothWeakIntegral

universe u g m n

/-- Two additive blocks for a radical of nilpotence class at most two.
The term in the central block can depend on both noncentral coordinates. -/
structure RadicalChart (K : Type u) (N : Type g) [AddCommGroup K] [TopologicalSpace K]
    [Group N] [TopologicalSpace N] (d e : ℕ) where
  chart : (Fin d → K) × (Fin e → K) ≃ₜ N
  correction : (Fin d → K) → (Fin d → K) → (Fin e → K)
  mul : ∀ a b x y, chart (a, b) * chart (x, y) = chart (a + x, b + correction a x + y)

namespace RadicalChart
variable {K : Type u} {N : Type g} [AddCommGroup K] [TopologicalSpace K]
  [Group N] [TopologicalSpace N] {d e : ℕ} (C : RadicalChart K N d e)

def box (s : Set K) : Set N :=
  C.chart '' ((Set.univ.pi fun _ : Fin d => s) ×ˢ (Set.univ.pi fun _ : Fin e => s))

variable [MeasurableSpace K] (μ : AdditiveHaarMeasure K)

def entries (d e : ℕ) : Measure ((Fin d → K) × (Fin e → K)) :=
  (Measure.pi fun _ : Fin d => μ.measure).prod (Measure.pi fun _ : Fin e => μ.measure)

def volume [MeasurableSpace N] : Measure N := (entries μ d e).map C.chart

end RadicalChart

/-- The common measure in additive coordinates, its calibration and the two
weak integral formulas with that precise normalization. -/
def RadicalMeasureStatement : Prop :=
  ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : AdditiveHaarMeasure K)
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
    (R : Reflection O) [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    {d e : ℕ} (C : RadicalChart K N d e),
    (C.volume μ).IsHaarMeasure ∧ (C.volume μ).IsMulRightInvariant ∧
    (∀ (ν : Measure N) [ν.IsHaarMeasure] (s : Set K), μ.measure s ≠ 0 → μ.measure s ≠ ⊤ →
      (ν = C.volume μ ↔ ν (C.box s) = μ.measure s ^ (d + e))) ∧
    (∀ (D : RadicalChart K N d e) (t : (Fin d → K) → (Fin e → K)),
      (∀ x y, D.chart (x, y) = C.chart (x, t x + y)) → D.volume μ = C.volume μ) ∧
    (∀ (π : SmoothRep.{0,g,m} ℂ L) (J : ((Reflection.outer O).ind π.representation).IntertwiningMap
        ((Reflection.outer O).ind (R.onOuter.act π.representation))),
      R.onOuter.Realizes π.representation (R.maximalMeasure (C.volume μ)) J ↔
        ∀ f : (Reflection.outer O).sections π.representation,
          HasIntegral π.representation (RadicalChart.entries μ d e)
            (fun z => f.1.1 (R.w⁻¹ * (C.chart z).val)) ((J f).1.1 1)) ∧
    (∀ (σ : SmoothRep.{0,g,n} ℂ R.fine.M) (J : (R.inner.ind σ.representation).IntertwiningMap
        (R.inner.ind (R.onInner.act σ.representation))),
      R.onInner.Realizes σ.representation (R.refinedMeasure (C.volume μ)) J ↔
        ∀ f : R.inner.sections σ.representation,
          HasIntegral σ.representation (RadicalChart.entries μ d e)
            (fun z => f.1.1 (R.w⁻¹ * (C.chart z).val)) ((J f).1.1 1))

end Langlands.Endoscopy.CoTempered.MainDiagram
