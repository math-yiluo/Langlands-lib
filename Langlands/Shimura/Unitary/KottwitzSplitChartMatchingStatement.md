# Kottwitz's stable orbital matching at the split charts

This module states Kottwitz's signed stable orbital matching
`StableOrbitalMatchingIdentity` (`KottwitzStableOrbitalMatching.lean`) at
the primes where the unitary group is split. It also states the case of
primes split in an imaginary quadratic subfield, and proves that this case
follows from the first statement. The module states the matching and does not
prove it.

## The split hypothesis

`IsSplitAbovePrime E K p` says that every finite place `v` of the totally
real field `E` above the rational prime `p` (an element of
`FinitePlacesAbove E (rationalPrimePlace p)`) splits in the quadratic
extension `K`. It uses the Library's `FiniteUnitary.IsSplitPlace E K v`
(`FiniteModels.lean`): there is an `E_v`-algebra isomorphism
`K ⊗_E E_v ≅ E_v × E_v` (`LocalCenter E K v`) that carries the
conjugation of `K/E` to the exchange of the two factors.

At such a prime, each place `v` of `E` above `p` has exactly two places
`w`, `w̄` of `K` above it, exchanged by complex conjugation, and
`K_w = E_v`. An unramified chart identifies `ℚ_p ⊗ A` with
`∏_{w ∣ p} M_n(K_w)`, and the similitude group `G(ℚ_p)` is then isomorphic
to `ℚ_p^× × ∏_{v ∣ p} GL_n(K_w)`, one factor for one chosen place `w` above
each `v`. This is the case in which the base change fundamental lemma for
general linear groups applies factor by factor. The module does not
construct this isomorphism.

## The matching at the split charts

`SplitChartStableOrbitalMatchingStatement` quantifies over the same data as
`StableOrbitalMatchingIdentity`: a totally real field `E`, a totally
complex quadratic extension `K` of `E`, a finite-dimensional algebra `A`
with a `SecondKindInvolution E K A` `σ`, a matrix size `n` and a prime
`p`. Under `IsSplitAbovePrime E K p` it asserts
`StableOrbitalMatchingIdentity B` for every
`c : UnramifiedChart σ (rationalPrimePlace p) n`, every embedding
`θ : ℂ →+* PadicAlgCl p`, every CM section `Φ` with `hΦ : IsCMSection E K Φ`,
every Hodge function `nfun`, every Frobenius power `j`, every
`D : TestDatum c θ nfun j` and every `B : SphericalBaseChange hΦ D`. Its
universe parameters are those of `StableOrbitalMatchingIdentity`: `u`, `v`
and `w` for `E`, `K` and `A`, and `uU` for the test datum.

This is the identity

\[
 \sum_{\gamma'} e(G_{\gamma'})\,O_{\gamma'}(f_j)
   =\sum_{\delta} e(I_{\delta})\,TO_{\delta}(\phi_j)
\]

at every semisimple `γ`, with its integrability and finiteness clauses, as
`StableOrbitalMatchingIdentity` formulates it. Kottwitz uses it at every
semisimple `γ_p`, citing Clozel and Labesse, to pass from (5.1) to (5.2)
in *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, pp. 662–663. The statement
covers singular semisimple elements as well as regular ones.

## The case of a prime split in an imaginary quadratic subfield

`SplitImaginaryQuadraticStableOrbitalMatchingStatement` quantifies over the
same data and an intermediate field `K₀` of `K/ℚ`, and replaces the split
hypothesis by `Harris.IsSplitImaginaryQuadratic p K₀` (`HarrisSetup.lean`):
`K₀` is a totally complex quadratic field with two distinct places above
`p`. This is the condition on `p` used for the Harris CM towers. The
conclusion is the same `StableOrbitalMatchingIdentity B`.

`isSplitAbovePrime_of_isSplitImaginaryQuadratic` proves that this
condition implies `IsSplitAbovePrime E K p`. Let `v` be a place of `E` above
`p`, and suppose that `v` does not split. Take the place
`q = placeAbove K v` of `K` above `v` (`NonsplitCompletionChart.lean`).
Then `p` lies in `q`, so `Harris.splitPlaceNeConjPlace`
(`HarrisSplitPlaceNeConjPlaceProof.lean`) shows that `q` differs from its
complex conjugate `Harris.conjPlace K q`. Here `K` is a CM field by
`IsCMField.ofCMExtension E K`. The conjugate place also lies over `v`
(`FiniteUnitary.conjPlace_liesOver_of_liesOver`, `SplitPlaceConjugatePair.lean`).
But `FiniteUnitary.eq_placeAbove_of_nonsplit` says that above a nonsplit place
every place of `K` equals `placeAbove K v`. So `q` equals its conjugate, a
contradiction.

`splitImaginaryQuadraticStableOrbitalMatching_of_splitChart` derives
`SplitImaginaryQuadraticStableOrbitalMatchingStatement` from
`SplitChartStableOrbitalMatchingStatement` in the same universes by this
implication.
