import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.PiTwistedOrbitalProduct

/-! # Orbital integrals with a normalized compact open tail -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- A finite family of local orbital integrals, with a compact open tail.
The ambient box equality fixes the normalization. -/
def SimilitudeSplitOrbitalProduct : Prop :=
  ∀ {I : Type} [Fintype I] {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {J X : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : (∀ i, H i) × J ≃ₜ* X) (θ : ∀ i, H i →* H i) (θJ : J →* J) (Θ : X →* X),
    (∀ i, Continuous (θ i)) → Continuous θJ →
    (∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2)) →
    ∀ (δ : X) (a : ∀ i, H i) (b : J), D.symm δ = (a, b) →
    (∀ c d : twistedCentralizer Θ δ, c * d = d * c) →
    ∀ (U : OpenSubgroup J), IsCompact (U : Set J) → (∀ z ∈ U, θJ z ∈ U) → b ∈ U →
    IsTwistedCosetCondition θJ b (U : Set J) →
    ∀ (μ : ∀ i, Measure (H i)) (m : ∀ i, SimilitudeLocalOrbitalMeasures (θ i) (μ i))
      (μX : Measure X) [μX.IsHaarMeasure] [μX.IsMulRightInvariant],
    (∀ A : ∀ i, Set (H i), (∀ i, MeasurableSet (A i)) →
      μX {x | (∀ i, (D.symm x).1 i ∈ A i) ∧ (D.symm x).2 ∈ U} = ∏ i, μ i (A i)) →
    ∀ (M : Measure (twistedCentralizer Θ δ)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (twistedCentralizer Θ δ))),
    IsCompatible (twistedCentralizer Θ δ) μX M ν →
    ∀ (B : ∀ i, Set (H i)), (∀ i, MeasurableSet (B i)) → ∀ f : ∀ i, H i → ℂ,
    ((M {c | (∀ i, (D.symm c.val).1 i ∈ B i) ∧ (D.symm c.val).2 ∈ U}).toReal : ℂ) *
      twistedOrbitalIntegral Θ δ ν (fun x => (∏ i, f i ((D.symm x).1 i)) *
        (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2) =
      (∏ i, (((m i).centralizer (a i) (Subtype.val ⁻¹' B i)).toReal : ℂ)) *
        ∏ i, (m i).value (f i) (a i)

end Langlands.BaseChange.Unitary
