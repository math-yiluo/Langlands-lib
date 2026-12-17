import Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning
import Mathlib.Topology.LocallyConstant.Basic

/-! # Separating equivariant distributions on a finite union of orbits -/

noncomputable section
open Set MulAction

namespace Langlands.HarmonicAnalysis.Distribution

universe u v

/-- On a transitive space one test suffices, even if there is no nonzero
orbital distribution transforming by the given character. -/
def TransitiveCharacterTestStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsPretransitive G X] (ω : G →* ℂˣ), IsLocallyConstant ω →
    ∃ f : SchwartzBruhat X, ∀ D : Distribution X,
      (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) → D f = 0 → D = 0

/-- The tests are chosen simultaneously for all the equivariant distributions
supported on the specified closed subset. Count only the orbits in that subset. -/
def FiniteOrbitCharacterTestsStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    (ω : G →* ℂˣ), IsLocallyConstant ω → ∀ Z : Set X, IsClosed Z →
    (∀ (g : G) (x : X), x ∈ Z → g • x ∈ Z) →
    (Quotient.mk (orbitRel G X) '' Z).Finite →
    ∃ s : Finset (SchwartzBruhat X), s.card ≤ (Quotient.mk (orbitRel G X) '' Z).ncard ∧
      ∀ D ∈ supportedOn Z, (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) →
        (∀ f ∈ s, D f = 0) → D = 0

def TwistedOrbitTestsStatement : Prop :=
  TransitiveCharacterTestStatement.{u,v} ∧ FiniteOrbitCharacterTestsStatement.{u,v}

end Langlands.HarmonicAnalysis.Distribution
