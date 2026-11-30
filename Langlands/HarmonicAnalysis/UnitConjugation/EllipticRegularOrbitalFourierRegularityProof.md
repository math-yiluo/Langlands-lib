# The elliptic case of Harish-Chandra's Theorem 1.1: proof

`Langlands.HarmonicAnalysis.ellipticRegularOrbitalFourierRegularity` proves
`Langlands.HarmonicAnalysis.EllipticRegularOrbitalFourierRegularityStatement.{u,v}`, the
elliptic case of the local summability part of Harish-Chandra's Theorem 1.1 for unit
conjugation on a finite-dimensional semisimple algebra `A` over a nonarchimedean local
field `F` of characteristic zero. Let `X` be a regular element of `A` that is elliptic:
every idempotent of `A` commuting with `X` is central. For Haar measures on `Aˣ` and on
the centralizer of `X`, a compatible quotient measure and convergent orbital integrals,
the Fourier transform of the orbital distribution of `X` is integration against a locally
integrable function on `A`. The field and algebra universes are independent, `A` may be a
finite product, and its simple factors need not be split. No hypothesis is added to the
statement.

## The proof in this module

The Lean proof is the single application

```
ellipticRegularOrbitalFourierReduction ellipticFourierAveraging
```

of two theorems of the Library.

* `ellipticRegularOrbitalFourierReduction`
  (`EllipticRegularOrbitalFourierReduction`) proves the implication
  `EllipticFourierAveragingStatement → EllipticRegularOrbitalFourierRegularityStatement`.
* `ellipticFourierAveraging` (`RegularOrbitalFourierRegularityProof`) proves
  `EllipticFourierAveragingStatement` without hypotheses.

The rest of this page describes the arguments behind these two theorems, as the modules
named below implement them.

## From the averaging statement to the elliptic case

Write `Q = Aˣ / Z` for the quotient of the unit group by its centre and `x.Y` for
conjugation. `EllipticFourierAveragingStatement` concerns a Schwartz–Bruhat test `g`
supported in the conjugation saturation of the regular elliptic elements commuting with
`X`, with Fourier transform `ĝ`: for a Haar measure on `Q`, the functions
`q ↦ ∫ f(Y) ĝ(q.Y) dY` are integrable on `Q`, and their integrals are `∫ θ f dμ` for one
locally integrable `θ`.

`ellipticRegularOrbitalFourierReduction` uses `ellipticOrbitalAveragingComparison`,
applied to Howe's finiteness theorem `lieAlgebraHoweFiniteness`. The comparison gives a
Haar measure `ρ` on `Q` such that for each compact `K ⊆ A` there are such a test `g` and
a real `m > 0` with

```
∫_Q ∫_A f(Y) ĝ(q.Y) dY dρ(q) = m · μ̂_X(f)
```

for every test `f` supported in `K`, where `μ̂_X` is the Fourier transform of the orbital
distribution of `X`. Every point of `A` has a compact open neighbourhood `L`. The
averaging statement, applied to the test `g` belonging to `L`, gives a locally integrable
`θ`, and `m⁻¹ θ` is a density for `μ̂_X` on tests supported in `L`. These local densities
are glued by `Distribution.exists_locallyIntegrableDensity_of_locally`.

## The averaging statement

`ellipticFourierAveraging` is
`ellipticFourierAveragingFromNormalizedBound normalizedCartanOrbitalBound`.

`ellipticFourierAveragingFromNormalizedBound` derives the averaging statement from
`NormalizedCartanOrbitalBoundStatement`, the boundedness of the discriminant-normalized
orbital integrals of a test on the regular part of every Cartan. It applies
`ellipticFourierTruncationReduction`, which obtains the density as a limit of truncated
averages over compact parts of `Q` by dominated convergence, and
`ellipticFourierCartanDomination`, which bounds the truncated averages on the regular
points of a Cartan. The majorant is locally integrable by
`locallyIntegrable_cartanLogMajorant_of_normalizedBound` (`RegularCartanLogMajorant`).
That module combines the normalized bound with the finiteness of the conjugacy classes of
regular Cartans (`FiniteRegularCartanClasses`), the fact that the regular set is conull
(`RegularSetConull`), the local integrability of a small negative power of the
discriminant on a Cartan (`CartanDiscriminantNegativePower`), and the Weyl integration
formula `lintegral_cartanOrbitalPoint` (`RegularCartanWeylFormula`) for one Cartan
`C`, the centralizer of a regular element, with unit group `H`: the integral over
`(H \ Aˣ) × C` of `|η(y)| · f(g⁻¹ y g)` is a positive finite multiple of the integral of
`f` over the set of conjugates of the regular elements of `C`.

`normalizedCartanOrbitalBound` is `normalizedCartanOrbitalBoundFromNilpotent` applied to
`lieAlgebraNilpotentInvariantSpanReduction lieAlgebraNilpotentOrbitalConvergence` (the
nilpotent orbital distributions span the invariant distributions supported on the
nilpotent cone) and to `lieAlgebraNilpotentOrbitalHomogeneity` (their homogeneity under
dilation). The implication is a strong induction on the dimension of the algebra.

## Sources

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
DeBacker and Sally, University Lecture Series 16 (AMS, 1999), §1. Theorem 1.1 is on
printed p. 5. §1.4, printed p. 11, reduces it to elliptic Cartan subalgebras, and
§§1.5–1.6, printed pp. 11–13 (Lemma 1.15, Corollary 1.16, Lemma 1.17, Theorem 1.18 and
Lemma 1.19) prove the elliptic case: Lemma 1.19 compares `μ̂_X` with the average
`Θ(f) = ∫_{G/Z} ∫ f(Y) ĝ(x.Y) dY dx*`, and Theorem 1.18 shows that `Θ` is a locally
summable function. The Library argument takes the quotient by the full centre of `Aˣ`.
The Weyl integration formula is Lemma 1.8, printed p. 8, of the same notes. The
boundedness of normalized orbital integrals is the Lie algebra form of Theorem 13,
printed pp. 63–64, of Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*,
notes by G. van Dijk, Lecture Notes in Mathematics 162 (Springer, 1970).

The statement proved here does not include the two further clauses of Theorem 1.1, local
constancy of the density on the regular set and local boundedness of its product with
the square root of the discriminant.
