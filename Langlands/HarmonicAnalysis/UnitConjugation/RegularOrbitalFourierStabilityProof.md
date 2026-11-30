# The space `D₀` is stable under the Fourier transform: proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityProof`
proves `Langlands.HarmonicAnalysis.LieAlgebraRegularOrbitalFourierStabilityStatement.{u, v}`
as the theorem `Langlands.HarmonicAnalysis.lieAlgebraRegularOrbitalFourierStability`.

Let `F` be a nonarchimedean local field of characteristic zero and `A` a finite-dimensional
semisimple `F`-algebra with its module topology, regarded as the Lie algebra of its unit group
`Aˣ` acting by conjugation `X ↦ u X u⁻¹`. Let `ψ` be a nontrivial continuous unitary character
of `F`, `B` an invariant pairing on `A` and `μ` an additive Haar measure on `A`. If all regular
orbital integrals of a Schwartz–Bruhat function `f` vanish (`RegularOrbitalVanishing F A f`,
Harish-Chandra's `f ∈ D₀`), then all regular orbital integrals of its Fourier transform
`f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)` (`pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f`) vanish.
The field lies in universe `u` and the algebra in an independent universe `v`; finite products
of simple algebras and nonsplit simple factors are included, and no hypothesis is added to the
statement.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15), §3.5,
printed p. 28, Lemma 3.16 (Lemma 8): "Suppose `f ∈ D₀` and `t ∈ Ω^×`. Then `f̂` and `f_t` are
also in `D₀`." The theorem proved here is the assertion about `f̂`.

## Proof

The Lean proof is the application

`lieAlgebraRegularOrbitalFourierStabilityFromDensity lieAlgebraRegularOrbitalDensity`.

Its route differs from Harish-Chandra's. In his notes Lemma 3.16 is proved before Theorem 3.1
(§3, printed p. 17: every invariant distribution annihilates `D₀`) and is used in the proof of
that theorem: `φ_{f̂}(H₀)` is written as the integral of `f` against the locally summable
function of Theorem 1.1 and expanded by the Weyl integration formula. Here the lemma is
deduced from Theorem 3.1.

*Theorem 3.1.* `lieAlgebraRegularOrbitalDensity` (module `RegularOrbitalDensityProof`) proves
`LieAlgebraRegularOrbitalDensityStatement.{u, v}`: for all `F` and `A` as above, every
conjugation-invariant distribution on `A` annihilates every `f ∈ D₀`. That proof does not use
the theorem of this module: it obtains the Fourier stability it needs, in each dimension of its
induction, from `fourierStabilityFromOffCone` (module `FourierStabilityFromOffCone`), whose
inputs are the local summability of the Fourier transforms of regular orbital distributions
and the density assertion for tests vanishing on the central translates of the nilpotent cone
(the induction is in the module `RegularOrbitalDensityFromLocalSummability`).

*From Theorem 3.1 to Lemma 3.16.* `lieAlgebraRegularOrbitalFourierStabilityFromDensity`
(module `RegularOrbitalFourierStabilityFromDensity`) proves the implication
`LieAlgebraRegularOrbitalDensityStatement.{u, v} →
LieAlgebraRegularOrbitalFourierStabilityStatement.{u, v}`. Let `f ∈ D₀`, let `X` be regular
and let `ν` be a quotient measure on the quotient of `Aˣ` by the centralizer of `X`, compatible
with Haar measures and with absolutely convergent orbital integrals. The orbital distribution
`μ_X` is conjugation invariant. Its Fourier transform `μ̂_X`, defined by `μ̂_X(g) = μ_X(ĝ)`, is
again conjugation invariant, because conjugation preserves the pairing `B` and the Haar
measure `μ` (`UnitConjugation.distributionFourier_isConjugationInvariant`). Theorem 3.1
applied to `μ̂_X` and `f` gives `μ_X(f̂) = μ̂_X(f) = 0`. So every regular orbital integral of
`f̂` vanishes.

The two theorems are stated at the same pair of universes `{u, v}`, so the application proves
the statement at independent universes.
