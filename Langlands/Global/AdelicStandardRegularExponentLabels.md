# Regular Eisenstein constant-term exponents in a standard family

Fix a standard parabolic family over a number field in universe zero,
with a finite relative Weyl group and monic split component factors into
the maximal split torus. Let \(I\) be the inducing index and \(K\) a
maximal compact subgroup that serves the minimal standard parabolic in
the Iwasawa decomposition. Let \(\phi\) be an automorphic function on
\(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\). The automorphy hypotheses
use the archimedean part of \(K\), a smoothness presentation of \(G\) and
a closed matrix representation.
For each \(Q\le I\), assume its constant term \(C_Q\phi\) is supplied as
a finite sum of automorphic functions with polynomial orbits of common
degree bound \(n\). Each raw exponent \(\eta\) in these expansions
satisfies `HasInducingExponentRootBound`. The real part of
\(\eta-\rho_Q\) on \(A_Q\) is a nonpositive linear combination of
restrictions of simple roots of the inducing Levi.

`standardRegularExponentLabels` proves
`StandardRegularExponentLabelsStatement`. There is a single bound on
the number of affine labels for all target indices \(J\) of the fixed
family. For each \(J\), the finite list and degree bound work throughout
a sufficiently regular chamber. Each label satisfies the half-modulus
norm bound at imaginary parameters and dominant positive split points.

The proof indexes the Bruhat pieces by the minimal Weyl double coset
representatives. It uses `eisensteinConstantTerm` for the regular
threshold, integrability of the intertwining integrands, summability of
the series and the constant-term equality. A coset representative can
be absorbed into the external argument, so integrability at its
translates gives integrability at every base point. `constantTermAutomorphy`
gives continuity and radical and rational Levi invariance of the
inducing constant terms. The affine labels of each contribution come
from `pieceSeries_exponentExpansion`. Minimality gives positivity on
the inducing simple roots, so `pieceSeries_exponentBound` gives the
bound on the labels. The proof takes the dependent finite sum over
the pieces and their source exponents, and bounds the resulting
cardinality by its supremum over the finite set of target indices.

This proves the fixed-family construction in the regular chamber from
Lapid, *On the asymptotic inner product of truncated Eisenstein series*,
Proposition 4, (13) and Lemma 6, printed pp. 321–322, with the degree
bound as in Delorme, *On the spectral theorem of Langlands*, §4.1,
(4.4). The signed inducing expansions are hypotheses of this
construction.
