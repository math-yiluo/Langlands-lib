import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution

/-! # Regular subgroup orbital vanishing and density -/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation QuotientIntegration

universe u v

/-- Vanishing of the orbital integrals of a test function on the subgroup orbit of `X`. -/
def SubgroupOrbitalVanishingAt {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (Γ : Subgroup Aˣ) (X : A) (f : SchwartzBruhat A) : Prop :=
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    [BorelSpace (LeftQuotient (conjugationCentralizer X))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer X)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))),
    IsCompatible (conjugationCentralizer X) μG μH ν →
      ∀ hconv : OrbitalIntegralConverges X ν, subgroupOrbitalDistribution X Γ ν hconv f = 0

/-- Vanishing of all regular orbital integrals for the subgroup `Γ`. -/
def RegularSubgroupOrbitalVanishing (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]
    [FiniteDimensional F A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (Γ : Subgroup Aˣ) (f : SchwartzBruhat A) : Prop :=
  ∀ X ∈ regularSet F A, SubgroupOrbitalVanishingAt Γ X f

/-- Regular orbital density for large subgroups of a fixed semisimple algebra. -/
def SubgroupRegularOrbitalDensityFor (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] : Prop :=
  ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
      ∀ f : SchwartzBruhat A, RegularSubgroupOrbitalVanishing F Γ f →
        ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T → T f = 0

/-- Harish-Chandra's regular orbital density assertion for large subgroups of units. -/
def LieAlgebraSubgroupRegularOrbitalDensityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    SubgroupRegularOrbitalDensityFor F (A := A)

end Langlands.HarmonicAnalysis
