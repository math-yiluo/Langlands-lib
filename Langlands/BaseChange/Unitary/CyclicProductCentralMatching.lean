import Langlands.BaseChange.CyclicProductConvolution

/-! # Central averages in cyclic product transfer -/

open Topology MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Transfer after averaging along central translates, with the factor measured
by the pushforward on the parameter space. -/
def CyclicProductCentralMatching : Prop :=
  ∀ {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (ρ : Measure K) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
    (j : K →* G), Continuous j →
    (∀ x y : G, ∃ k : K, y⁻¹ * x * y = (j k)⁻¹ * x * j k) →
    ∀ {m : ℕ} (κ : H ≃ₜ* (Fin (m + 1) → G)) (σ : H →* H)
      (hshift : ∀ (x : H) (i : Fin m), κ (σ x) i.castSucc = κ x i.succ)
      (hwrap : ∀ x : H, κ (σ x) (Fin.last m) = (MonoidHom.id G) (κ x 0)),
    Continuous σ → ∀ (f : C_c(G, ℂ)) (φ : C_c(H, ℂ)),
    (∀ q : C_c(G, ℂ), (∀ x y : G, q (y⁻¹ * x * y) = q x) →
      (∫ x, f x * q x ∂μ) = ∫ y, φ y * q (List.ofFn (κ y)).prod ∂η) →
    ∀ δ : H,
    let β := (List.ofFn (κ δ)).prod
    let C := twistedCentralizer σ δ
    let Z := twistedCentralizer (MonoidHom.id G) β
    ∀ (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
      (μZ : Measure Z) [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
      (νC : Measure (LeftQuotient C)) (νZ : Measure (LeftQuotient Z)),
    IsCompatible C η μC νC → IsCompatible Z μ μZ νZ →
    MeasurePreserving (cyclicProductCentralizerEquiv κ σ (MonoidHom.id G) hshift hwrap δ) μC μZ →
    ∀ {A : Type*} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
      [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
      (ξ : Measure A) [IsFiniteMeasureOnCompacts ξ] (d : ℝ≥0)
      (r : A → A) (s : A → G) (t : A → H),
    IsClosedEmbedding r → Measure.map r ξ = d • ξ → IsClosedEmbedding s →
    (∀ a x, Commute (s a) x) → Continuous t →
    (∀ a y, (List.ofFn (κ (t a * y))).prod = s (r a) * (List.ofFn (κ y)).prod) →
    twistedOrbitalIntegral σ δ νC (fun y => ∫ a, φ (t a * y) ∂ξ) =
      d • twistedOrbitalIntegral (MonoidHom.id G) β νZ (fun x => ∫ a, f (s a * x) ∂ξ)

end Langlands.BaseChange.Unitary
