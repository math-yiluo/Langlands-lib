import Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation

/-! # A single compact picture and measure system for unramified continuation -/

open MeasureTheory Topology

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v t

/-- Reduction of p-adic same-Levi continuation to one common Iwasawa compact
open subgroup and one system of invariant quotient measures. -/
def SinglePictureContinuationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {ι : Type t} (std : ι → Parabolic G) (i : ι) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (std i).M V) {n : ℕ}
    (H : (std i).M →* Multiplicative (Fin n → ℤ)) (q : ℝ),
    Continuous H → (∀ j, IsClosed ((std j).P : Set G) ∧ Continuous (std j).split.projection) →
    ∀ K₀ : Subgroup G, IsCompact (K₀ : Set G) → IsOpen (K₀ : Set G) →
    (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K₀, g = p * k) →
    ∀ [∀ Q Q' : LeviParabolic (std i).M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
      [∀ Q Q' : LeviParabolic (std i).M, BorelSpace (WeylQuotient Q.N Q'.N 1)]
      (ν : ∀ Q Q' : LeviParabolic (std i).M, Measure (WeylQuotient Q.N Q'.N 1)),
      (∀ Q ∈ parabolicsWithLevi std (std i).M, ∀ Q' ∈ parabolicsWithLevi std (std i).M,
        ν Q Q' ≠ 0 ∧ IsFiniteMeasureOnCompacts (ν Q Q') ∧
          ∀ n : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) n)
            (ν Q Q') (ν Q Q')) →
      ∀ J : ∀ s, SameLeviFamily (std i).M (unramifiedTwist π H q s),
        SameLeviFamily.MeromorphicOn K₀ (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) J →
        SameLeviFamily.RealizesOn (parabolicsWithLevi std (std i).M)
            (unramifiedTwist π H q) ν J →
        HasUnramifiedContinuation std i π H q

end Langlands.Endoscopy.GenericIntertwining
