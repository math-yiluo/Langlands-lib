import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Haar transport on compact open subgroups -/

open MeasureTheory

namespace Langlands.Ngo.Nonstandard

/-- A homomorphism restricts to an isomorphism from the given compact open subgroup
onto an open subgroup. Compactness and separation give continuity of the inverse. -/
def IsCompactOpenIso {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (f : G →* H) (U : OpenSubgroup G) : Prop :=
  Continuous f ∧ IsCompact (U : Set G) ∧ Set.InjOn f (U : Set G) ∧ IsOpen (f '' (U : Set G))

/-- Compatibility of actual Haar measures under a local isomorphism. -/
def MatchesHaar {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H]
    (f : G →* H) (μ : Measure G) (ν : Measure H) : Prop :=
  μ.IsHaarMeasure ∧ ν.IsHaarMeasure ∧
    ∃ U : OpenSubgroup G, IsCompactOpenIso f U ∧ μ (U : Set G) = ν (f '' (U : Set G))

/-- Either Haar measure determines the other, and matching on one compact open
subgroup gives equality on all measurable parts of every such subgroup. -/
def HaarTransportStatement {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] (f : G →* H) : Prop :=
  (∃ U : OpenSubgroup G, IsCompactOpenIso f U) →
  (∀ μ : Measure G, μ.IsHaarMeasure → ∃! ν : Measure H, MatchesHaar f μ ν) ∧
  (∀ ν : Measure H, ν.IsHaarMeasure → ∃! μ : Measure G, MatchesHaar f μ ν) ∧
  ∀ (μ : Measure G) (ν : Measure H), MatchesHaar f μ ν →
    ∀ U : OpenSubgroup G, IsCompactOpenIso f U →
    ∀ s : Set G, MeasurableSet s → s ⊆ (U : Set G) → μ s = ν (f '' s)

/-- The power map is bijective on some compact open subgroup of the target. -/
def IsLocalPowerAutomorphism (H : Type*) [CommGroup H] [TopologicalSpace H] (n : ℕ) : Prop :=
  ∃ V : OpenSubgroup H, IsCompact (V : Set H) ∧
    Set.BijOn (fun y : H => y ^ n) (V : Set H) (V : Set H)

/-- Compare two integral multiples of one rational homomorphism by passing to a
common multiple. The power maps need only be automorphisms near the identity. -/
def HaarPowerStatement {G H : Type*} [Group G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f g : G →* H) (m n : ℕ) : Prop :=
  Continuous f → Continuous g → IsLocalPowerAutomorphism H m → IsLocalPowerAutomorphism H n →
  (∀ x, f x ^ m = g x ^ n) →
  ∀ (μ : Measure G) (ν : Measure H), MatchesHaar f μ ν ↔ MatchesHaar g μ ν

end Langlands.Ngo.Nonstandard
