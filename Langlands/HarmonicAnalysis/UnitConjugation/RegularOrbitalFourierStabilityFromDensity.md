# Fourier stability of `D₀` from the density of regular orbital integrals

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityFromDensity`
states, as
`Langlands.HarmonicAnalysis.LieAlgebraRegularOrbitalFourierStabilityFromDensityStatement.{u, v}`,
the implication

`LieAlgebraRegularOrbitalDensityStatement.{u, v} → LieAlgebraRegularOrbitalFourierStabilityStatement.{u, v}`,

and proves it: `Langlands.HarmonicAnalysis.lieAlgebraRegularOrbitalFourierStabilityFromDensity`.
Both sides concern the Lie algebra `A` of the unit group `Aˣ` of a finite-dimensional semisimple
algebra over a nonarchimedean local field `F` of characteristic zero, for a field in universe
`u` and an algebra in universe `v`, with finite products and nonsplit simple factors included.

- The premise is Harish-Chandra's Theorem 3.1 (module
  `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityStatement`): a
  Schwartz–Bruhat function `f` all of whose regular orbital integrals vanish (`f ∈ D₀`,
  `RegularOrbitalVanishing F A f`) is annihilated by every conjugation-invariant distribution on
  `A`.
- The conclusion is the Fourier half of his Lemma 3.16 (module
  `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityStatement`): for
  every nontrivial unitary character `ψ` of `F`, every invariant pairing `B` and every additive
  Haar measure `μ` on `A`, `f ∈ D₀` implies `f̂ ∈ D₀`, where
  `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)` (`pairingFourierSB`).

The module proves neither Theorem 3.1 nor Lemma 3.16; it proves that the first implies the
second.

## Provenance

The implication is not stated as such by Harish-Chandra; it is a direct consequence of the two
results and of the definitions. In Harish-Chandra's notes Lemma 3.16 is an ingredient of the
proof of Theorem 3.1 and is proved independently of it, from Theorem 1.1 (local summability of
the Fourier transforms of regular orbital integrals) and the Weyl integration formula. The
implication proved here runs the other way: once Theorem 3.1 is known by a proof that does not
use Lemma 3.16, Lemma 3.16 follows from it, because the Fourier transform of an orbital
distribution is an invariant distribution and its value at `f` is the orbital integral of `f̂`.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15):
§3, printed p. 17, Theorem 3.1 (Theorem 10): "We have `T(f) = 0` for `T ∈ J` and `f ∈ D₀`";
§3.5, printed p. 28, Lemma 3.16 (Lemma 8): "Suppose `f ∈ D₀` and `t ∈ Ω^×`. Then `f̂` and
`f_t` are also in `D₀`." The Fourier transform of a distribution is `T̂(f) = T(f̂)`
(Introduction, printed p. 2).

## Declarations

- `UnitConjugation.distributionFourier_isConjugationInvariant`: for an invariant pairing `B`
  and an additive Haar measure `μ`, the Fourier transform
  `distributionFourier ψ hB.isSymm hB.nondegenerate μ D` of a conjugation-invariant
  distribution `D` is conjugation invariant.
- `UnitConjugation.regularOrbitalVanishing_pairingFourierSB_of_regularOrbitalDensityFor`: the
  implication for a single algebra `A` with its module topology and Borel σ-algebras on `A` and
  `Aˣ`: `RegularOrbitalDensityFor F A` implies that `pairingFourierSB ψ hB.isSymm
  hB.nondegenerate μ` maps `D₀` to `D₀`.
- `LieAlgebraRegularOrbitalFourierStabilityFromDensityStatement` and its proof
  `lieAlgebraRegularOrbitalFourierStabilityFromDensity`: the implication for all fields and
  algebras at the universes `{u, v}`.

## Proof

*Invariance of `T̂`.* The Library's `fourierConjugation` (module `FourierConjugation`) shows
that the transpose of `bicharacterFourierSB μ he` maps conjugation-invariant distributions to
conjugation-invariant ones as soon as every conjugation `Ad u : X ↦ u X u⁻¹` preserves the
measure `μ` and the bicharacter `e`. For `e(Y, X) = ψ(B(Y, X))`
(`isSelfDualBicharacter_pairingCharacter`), `distributionFourier` is this transpose. The
measure hypothesis is `pairingHaarPreservation` (module `PairingHaar`: `Ad u` preserves `B`,
so its determinant squares to `1` and its Haar modulus is `1`); the bicharacter hypothesis is
the invariance `B(u X u⁻¹, u Y u⁻¹) = B(X, Y)` of `IsInvariantPairing`.

*One algebra.* Let `f ∈ D₀`, let `X` be regular, and let `ν` be a quotient measure on
`C \ Aˣ` (`C` the centralizer of `X`) compatible with Haar measures `μG` on `Aˣ` and `μH` on
`C`, with absolutely convergent orbital integrals. The orbital distribution
`μ_X = orbitalDistribution X ν hconv` is conjugation invariant
(`orbitalDistribution_isConjugationInvariant`, using the right invariance of the compatible
measure `ν`), so `μ̂_X = distributionFourier ψ hB.isSymm hB.nondegenerate μ μ_X` is conjugation
invariant by the first step. The hypothesis `RegularOrbitalDensityFor F A` applied to `f` and
`μ̂_X` gives `μ̂_X(f) = 0`, and `μ̂_X(f) = μ_X(f̂)` holds by definition
(`distributionFourier_apply`). Hence every regular orbital integral of `f̂` vanishes.

*All algebras.* `LieAlgebraRegularOrbitalDensityStatement` is `RegularOrbitalDensityFor F A`
for every `F` and `A` (`lieAlgebraRegularOrbitalDensityStatement_iff`); the single-algebra
result, applied with the module topology's topological ring structure
`IsModuleTopology.isTopologicalRing F A`, gives the conclusion for every `F` and `A`.
