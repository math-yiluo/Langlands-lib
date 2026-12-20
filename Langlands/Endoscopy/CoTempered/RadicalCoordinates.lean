import Langlands.Endoscopy.CoTempered.RawIntegral

/-! # Both Weyl integrals in the coordinates of the maximal radical -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General GenericIntertwining MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe g m n

namespace Reflection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
  (R : Reflection O)

/-- Use exactly the same group elements in the larger radical. -/
def liftRadical : N →* R.fine.N := Subgroup.inclusion (NestedParabolic.unipotent_le R.fine.radical)

def maximalPoint (u : N) : R.maximalDomain := Quotient.mk _ u

def refinedPoint (u : N) : R.refinedDomain := Quotient.mk _ (R.liftRadical u)

variable [MeasurableSpace N]

def maximalMeasure [MeasurableSpace R.maximalDomain] (μ : Measure N) : Measure R.maximalDomain :=
  μ.map R.maximalPoint

def refinedMeasure [MeasurableSpace R.refinedDomain] (μ : Measure N) : Measure R.refinedDomain :=
  μ.map R.refinedPoint

end Reflection

/-- For the measures obtained from the same radical, both unnormalized Weyl
integrals can be tested on that radical at the identity alone. -/
def RadicalCoordinatesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
    (R : Reflection O) [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain] (μ : Measure N),
    (∀ u : N, R.Same u (R.liftRadical u)) ∧
    MeasurePreserving R.maximalPoint μ (R.maximalMeasure μ) ∧
    MeasurePreserving R.refinedPoint μ (R.refinedMeasure μ) ∧
    (∃ e : R.maximalDomain ≃ₜ R.refinedDomain,
      (∀ u, e (R.maximalPoint u) = R.refinedPoint u) ∧
      MeasurePreserving e (R.maximalMeasure μ) (R.refinedMeasure μ)) ∧
    (∀ (π : SmoothRep.{0,g,m} ℂ L) (J : ((Reflection.outer O).ind π.representation).IntertwiningMap
        ((Reflection.outer O).ind (R.onOuter.act π.representation))),
      R.onOuter.Realizes π.representation (R.maximalMeasure μ) J ↔
        ∀ (f : (Reflection.outer O).sections π.representation), HasIntegral π.representation μ (fun u : N => f.1.1 (R.w⁻¹ * u.val)) ((J f).1.1 1)) ∧
    (∀ (σ : SmoothRep.{0,g,n} ℂ R.fine.M) (J : (R.inner.ind σ.representation).IntertwiningMap
        (R.inner.ind (R.onInner.act σ.representation))),
      R.onInner.Realizes σ.representation (R.refinedMeasure μ) J ↔
        ∀ (f : R.inner.sections σ.representation), HasIntegral σ.representation μ (fun u : N => f.1.1 (R.w⁻¹ * u.val)) ((J f).1.1 1))

end Langlands.Endoscopy.CoTempered.MainDiagram
