# Matched auxiliary tests for a split supercuspidal factor

## Setting and statement

`SplitSupercuspidalAuxiliaryTestsStatement`, proved by
`splitSupercuspidalAuxiliaryTests`, has the following setting. \(F\) is a
nonarchimedean local field, the rank \(n\) is positive, and the split
algebra is the product of \(m+1\) copies of \(F\) with its cyclic shift.
`μF` and `μE` are Haar measures on \(\mathrm{GL}_n(F)\) and on
\(\mathrm{GL}_n\) of the split algebra, with their Borel structures, which
are compatible in the sense of `IsSplitProductHaar`. \(\rho\) is an
irreducible supercuspidal representation of \(\mathrm{GL}_n(F)\); its
admissibility is part of `GeneralLinear.IsSupercuspidal`, and the lower
traces below are taken for `μF`.

`SplitMatchedTensor μF μE f` packages, for a Schwartz–Bruhat test \(f\) on
\(\mathrm{GL}_n(F)\): an array of \(m+1\) lower tests whose first member is
\(f\) and whose ordered convolution for `μF` is \(f\); an actual
Schwartz–Bruhat test on the split group equal pointwise to the split tensor
of the array; concordance of that test with \(f\) for `μF` and `μE`; the
implication from vanishing constant terms of \(f\) to vanishing constant
terms of the upper test; and the implication from regular elliptic support
of \(f\) to σ-elliptic support of the upper test.

The statement has two branches, with separate lower tests.

1. There is a lower test \(f\) with a `SplitMatchedTensor`, vanishing
   constant terms, and trace of \(\rho\) equal to one.
2. Assume additionally that \(F\) has characteristic zero and that
   `TwistedSupercuspidalEllipticNonvanishingStatement` holds. This
   proposition is a hypothesis of the second branch; this module does not
   prove it. Then there is a lower test \(f\) with a `SplitMatchedTensor`,
   regular elliptic support, and nonzero trace of \(\rho\).

## Proof

For the first branch, the ordinary supercuspidal cutoff produces a
compactly supported cusp form with trace one on \(\rho\). The scalar action
of the centre needed for the cutoff follows from admissible Schur's lemma.
`splitMatchingUnitPadding` puts that test in the first coordinate of a
matching split tensor, leaving its ordered convolution equal to the
original test; this step uses that \(F\) is nonarchimedean, through compact
open subgroups. `splitTensorCuspForm` supplies the actual tensor test and
its vanishing constant terms.

For the second branch, the hypothesis
`TwistedSupercuspidalEllipticNonvanishingStatement` is applied to \(E=F\),
the identity automorphism and degree one. The intertwiner is the identity,
so the twisted trace is the ordinary trace for the same lower Haar measure,
and norm association in degree one is ordinary conjugacy. This gives a
regularly elliptically supported lower test with nonzero ordinary trace.
Unit padding again gives concordance and transfers elliptic support to the
upper side.

## Provenance

These are derived local inputs for the Library's comparison at the two
split auxiliary places. In Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, the
Deligne–Kazhdan trace formulas of Lemmas 2.4 and 2.5, printed pp. 13–14,
are stated under conditions (3), (4), (3′) and (4′) there: at one split
place the test is a coefficient of a supercuspidal representation, and at a
second split place it is supported on regular elliptic elements whose image
in the projective group is regular, the upper condition being imposed on
the product of the supports of the factors. The proof of Lemma 6.5,
printed p. 55, and the argument of §6.3, printed p. 56, choose such tests
at the two auxiliary places of the global comparison. The Library's
predicates are different: the cuspidal test is recorded by vanishing
constant terms with trace one, and the elliptic test by regular elliptic
support with σ-elliptic support of its split tensor. The source's
projective regularity and its global identity are not part of this
statement.
