import Langlands.HarmonicAnalysis.UnitConjugation.FourierConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityStatement

/-!
# Fourier stability of `D₀` from the density of regular orbital integrals

For the Lie algebra `A` of the unit group of a finite-dimensional semisimple algebra over a
nonarchimedean local field `F` of characteristic zero, Harish-Chandra's Theorem 3.1
(`LieAlgebraRegularOrbitalDensityStatement`: every conjugation-invariant distribution annihilates
`D₀`) implies the Fourier half of his Lemma 3.16
(`LieAlgebraRegularOrbitalFourierStabilityStatement`: `f ∈ D₀ ⇒ f̂ ∈ D₀`). The implication is
stated as `LieAlgebraRegularOrbitalFourierStabilityFromDensityStatement` and proved by
`lieAlgebraRegularOrbitalFourierStabilityFromDensity`; neither Theorem 3.1 nor Lemma 3.16 is
proved here.

The argument: for a regular `X` and a compatible quotient measure `ν`, the orbital integral of
`f̂` is the Fourier transform `μ̂_X` of the orbital distribution `μ_X` evaluated at `f`,
`μ_X(f̂) = μ̂_X(f)`. The distribution `μ_X` is conjugation invariant, and the Fourier transform
of a conjugation-invariant distribution is conjugation invariant
(`distributionFourier_isConjugationInvariant`, because conjugation preserves the pairing `B`
and the Haar measure `μ`). Theorem 3.1 applied to `μ̂_X` and `f ∈ D₀` gives `μ̂_X(f) = 0`.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), §3, printed p. 17, Theorem 3.1; §3.5, printed p. 28, Lemma 3.16.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation QuotientIntegration

namespace UnitConjugation

universe u v

section Invariance

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [MeasurableSpace A]
  [BorelSpace A]

/-- The Fourier transform `T̂(f) = T(f̂)` of a conjugation-invariant distribution, for an
invariant pairing `B`, is conjugation invariant. -/
theorem distributionFourier_isConjugationInvariant (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    {D : Distribution A} (hD : IsConjugationInvariant D) :
    IsConjugationInvariant (distributionFourier ψ hB.isSymm hB.nondegenerate μ D) :=
  fourierConjugation μ.measure
    (isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate) D
    (pairingHaarPreservation B μ.measure hB)
    (fun u x y => by
      simp only [pairingCharacter_apply, conjugationHomeomorph_apply, hB.conj_invariant]) hD

end Invariance

section Algebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- For a single algebra `A`: if every conjugation-invariant distribution on `A` annihilates
`D₀` (`RegularOrbitalDensityFor F A`), then `D₀` is stable under the Fourier transform
`pairingFourierSB` for every invariant pairing. -/
theorem regularOrbitalVanishing_pairingFourierSB_of_regularOrbitalDensityFor
    (hdens : RegularOrbitalDensityFor F A) :
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (f : SchwartzBruhat A),
      RegularOrbitalVanishing F A f →
        RegularOrbitalVanishing F A (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f) := by
  let := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ f hf X _ _ _ μG _ μH _ _ ν hcompat hconv
  have hD : IsConjugationInvariant (orbitalDistribution X ν hconv) :=
    orbitalDistribution_isConjugationInvariant X ν hcompat.right_invariant hconv
  exact hdens f hf _ (distributionFourier_isConjugationInvariant ψ hB μ hD)

end Algebra

end UnitConjugation

/-- Harish-Chandra's Theorem 3.1 for the unit groups of finite-dimensional semisimple algebras
(at the universes `{u, v}` of the field and the algebra) implies the Fourier half of his
Lemma 3.16 at the same universes. -/
def LieAlgebraRegularOrbitalFourierStabilityFromDensityStatement.{u, v} : Prop :=
  LieAlgebraRegularOrbitalDensityStatement.{u, v} →
    LieAlgebraRegularOrbitalFourierStabilityStatement.{u, v}

/-- Theorem 3.1 implies the Fourier half of Lemma 3.16: apply the density hypothesis to the
Fourier transform of each regular orbital distribution. -/
theorem lieAlgebraRegularOrbitalFourierStabilityFromDensity.{u, v} :
    LieAlgebraRegularOrbitalFourierStabilityFromDensityStatement.{u, v} := by
  intro hdens F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _
  exact regularOrbitalVanishing_pairingFourierSB_of_regularOrbitalDensityFor
    ((lieAlgebraRegularOrbitalDensityStatement_iff.mp hdens) F A)

end Langlands.HarmonicAnalysis
