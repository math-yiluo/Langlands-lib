# Comparison with the principal-series Banach extension

`PrincipalSeriesHolomorphicFamilyAgreementStatement` applies to the
upper triangular minimal parabolic of \(\mathrm{GL}_r(F)\), for
\(F=\mathbb R\) or \(\mathbb C\). The real diagonal split part and a
strictly decreasing diagonal regular element specify the parabolic.
The minimal compact inducing group is the diagonal sign group or
phase group, respectively. A continuous one-dimensional \(\sigma\)
and a split parameter \(\nu\) give the inducing character
\[
\chi_{\nu,i}(z)
  =\sigma(\operatorname{diag}_i(z/\|z\|))(1)
     \exp\bigl(\nu((\log\|z\|)E_{ii})\bigr).
\]
Here \(\operatorname{diag}_i(u)\) has entry \(u\) at \(i\) and entries
\(1\) elsewhere. `principalSeriesCharacter` supplies the modulus factor
using \(|z|_F=\|z\|^{[F:\mathbb R]}\).

The Library's `principalSeries` uses left covariance and right
translation. Inversion \(h(g)=s(g^{-1})\) identifies it with the
right-covariant normalized induced sections. Restriction after
inversion identifies its smooth functions and its compact-finite
functions with the corresponding spaces of the fixed compact picture.
The comparison requires the transported compact-finite maps to satisfy
`IsSmoothGKIntertwiner` at each parameter of the open domain.

The joint continuous extension into `DerivativeSmoothVectors` is
holomorphic in the parameter on every fixed vector of the compact
picture. Its order-zero evaluation gives the Banach-valued extension
of `PrincipalSeriesBanachExtension`. This extension agrees with the
given map on compact-finite functions and intertwines right
translation. For each compact subset \(Q\) of the open parameter set,
a single finite set of words of real matrix directions and a single
constant bound the Banach norm for every \(\nu\in Q\), using the
supremum norms on the orthogonal or unitary subgroup of the
right derivatives in those words.

This statement combines the holomorphic lifting of Bernstein–Krötz,
*Smooth Fréchet globalizations of Harish-Chandra modules*,
Israel J. Math. 199 (2014), 45–111, Theorem 11.7, with the
single-parameter property in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension`.
The uniform bound expresses joint continuity on compact parameter
sets in the right-derivative seminorms of the common smooth compact
picture. See [arXiv:0812.1684v3, pp. 49–50](https://arxiv.org/abs/0812.1684v3).
