# Kottwitz's matching at the split charts: the regular case and the singular passage

This module splits `SplitChartStableOrbitalMatchingStatement`
(`KottwitzSplitChartMatchingStatement.lean`) into two statements. The first
is the matching at regular semisimple elements, which the base change
fundamental lemma for general linear groups addresses. The second is the
passage from regular semisimple elements to all semisimple elements. The
module proves that the two together give the matching at the split charts.
It states both parts and does not prove either of them.

## The identity at one element

`StableOrbitalMatchingAt B gamma` is the clause of
`StableOrbitalMatchingIdentity B` (`KottwitzStableOrbitalMatching.lean`) at
one element `gamma` of the base group `G(ℚ_p)` (`LocalPoints σ
(rationalPrimePlace p)`), with the same body. If `gamma` is semisimple
(`IsSemisimple D.geometric gamma`), then:

- representatives exist for the conjugacy classes in the stable class of
  `gamma`, and for the twisted conjugacy classes of the elements of the
  extension group whose norm is stably conjugate to `gamma`;
- for any such representatives, any Haar measures that give the
  hyperspecial levels volume one, any measures on the coset spaces
  (`RegularOrbitalMeasures`), and any centralizer measures associated
  through a `CentralizerTangentVolume`, the orbital integrands are
  integrable;
- the two signed sums `ConjugacyRepresentatives.signedOrbitalIntegral`,
  with the Kottwitz signs `centralizerSign` of the centralizers, are equal;
- the ordinary sum vanishes when `gamma` is not a norm.

`stableOrbitalMatchingIdentity_iff_forall_at` says that
`StableOrbitalMatchingIdentity B` holds exactly when, under the hypotheses
`IsUnramifiedAt (rationalPrimePlace p) K` and `0 < j` of that identity,
`StableOrbitalMatchingAt B gamma` holds for every `gamma`. The two sides
unfold to the same proposition, so the proof is `Iff.rfl`.

## Regular semisimple elements

`IsRegularSemisimple C gamma`, for a geometric chart `C : GeometricChart c
θ` (`KottwitzLocalTestDatum.lean`), says that for every embedding
`i : K →+* ℂ` the matrix `pointMatrices C (AlgHom.id ℚ (PadicAlgCl p))
(baseGeometricPoints gamma) i` has a separable characteristic polynomial.
Here `pointMatrices` is the `i`-th matrix component of the image of `gamma`
in `ℚ̄_p ⊗_ℚ A`. Separability says that each component has `n` distinct
eigenvalues in `ℚ̄_p`. Over `ℚ̄_p` the similitude group is a product of the
similitude factor and general linear groups `GL_n` indexed by half of the
embeddings, and the component at the conjugate embedding is determined by
the component at `i` and the similitude factor. So the condition says that
the centralizer of `gamma` is a maximal torus, which is regular
semisimplicity in the usual sense. A regular semisimple element is
semisimple.

## The two statements

Both statements quantify over the data of
`SplitChartStableOrbitalMatchingStatement`: fields `E` and `K`, the algebra
`A` with its involution `σ`, the size `n`, a prime `p` with
`IsSplitAbovePrime E K p`, a chart `c`, an embedding `θ`, a CM section `Φ`
with `hΦ`, a Hodge function `nfun`, a Frobenius power `j`, a test datum `D`
and a spherical base change `B`. They also assume
`IsUnramifiedAt (rationalPrimePlace p) K` and `0 < j`. Their universe
parameters are those of `SplitChartStableOrbitalMatchingStatement`.

`SplitChartRegularStableOrbitalMatchingStatement` asserts
`StableOrbitalMatchingAt B gamma` for every regular semisimple `gamma`
(`IsRegularSemisimple D.geometric gamma`).

`SplitChartSingularPassageStatement` asserts, for the same data, that if
`StableOrbitalMatchingAt B gamma` holds for every regular semisimple
`gamma`, then it holds for every `gamma`. The hypothesis is the matching of
the regular semisimple orbital integrals of the two functions of this one
`B`, including the vanishing at regular elements that are not norms. In the
terms of Arthur and Clozel this says that `TestDatum.phi` and
`SphericalBaseChange.fj` are associated functions.

`splitChartStableOrbitalMatching_of_regular_of_passage` proves
`SplitChartStableOrbitalMatchingStatement` from the two statements, in the
same universes. Given the data, it rewrites the target by
`stableOrbitalMatchingIdentity_iff_forall_at`. Then it applies the passage
to the regular case for the same data.

## Mathematical sources

At a split prime the group `G(ℚ_p)` is a product of `ℚ_p^×` and groups
`GL_n(K_w)`, one for a place `w` of `K` above each place of `E` above `p`
(`KottwitzSplitChartMatchingStatement.md`). At regular semisimple elements
the stable conjugacy class of `GL_n` is one conjugacy class, and the
centralizers are tori, so the signs are trivial. The regular statement is
then the base change fundamental lemma for `GL_n` (`fundamentalLemma`,
`Langlands/BaseChange/FundamentalLemma.lean`), applied factor by factor
after reducing the products of unramified fields in each factor to one
field ([Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120, 1989,
Chapter 1, §5]).

The singular passage for `GL_n` and a cyclic extension of local fields is
Lemma 3.6 of Arthur and Clozel (Chapter 1, printed pp. 26–27). For
associated functions `φ` on `G(E)` and `f` on `G(F)` and semisimple `γ` in
`G(F)`, the stable orbital integral of `f` at `γ` is `0` if `γ` is not a
norm, and is `e(δ)` times the twisted orbital integral of `φ` at `δ` if
`γ = Nδ`, with compatible measures on the centralizers. The vanishing
follows from Shalika germ expansions, because the norm map of a torus has
compact fibres. The identity follows by descent to the twisted centralizer
and Rogawski's Lemma 3.7 for inner forms of `GL_m` (Arthur and Clozel,
printed p. 27). For a general unramified group the same passage is
Proposition 7.2 of Clozel, [*The fundamental lemma for stable base
change*, Duke Math. J. 61 (1990), §7, pp. 297–301](https://doi.org/10.1215/S0012-7094-90-06112-5),
which yields Theorem 7.1 there. Clozel's proof uses descent to the twisted
centralizer, the germ expansion (7.4), the homogeneity of Shalika germs
(7.5) and Kottwitz's argument for inner forms in *Tamagawa numbers*
(Ann. of Math. 127 (1988)), §3.
