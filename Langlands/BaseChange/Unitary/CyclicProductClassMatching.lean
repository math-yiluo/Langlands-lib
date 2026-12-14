import Langlands.BaseChange.CyclicProductConvolution

/-! # Cyclic product transfer from class function pairings -/

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- On a group whose conjugations are realized by a compact group, matching
against class functions gives matching orbital integrals along cyclic products
with the corresponding centralizer measures. -/
def CyclicProductClassMatching : Prop :=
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
    twistedOrbitalIntegral σ δ νC φ = twistedOrbitalIntegral (MonoidHom.id G) β νZ f

end Langlands.BaseChange.Unitary
