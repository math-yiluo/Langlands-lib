# Meromorphic relative Eisenstein series under a change of compact

## Statement

`RelativeEisensteinCompactContinuationStatement` concerns nested standard parabolics
\(P = P_I \subset Q = P_J\) over a number field and two compacts \(K\) and \(L\) of
\(G(\mathbb A)\), both Iwasawa for the smaller parabolic \(P\). Assume that \(K\) and \(L\) are
maximal compact subgroups. For a matrix representation \(\rho\) of \(G\), smoothness data, and an
inducing form \(\varphi\) that is square-integrable for \(P\) with respect to \(K\), it provides
an archimedean element \(b\), finitely many inducing forms \(v_j\) that are square-integrable for
\(P\) with respect to \(L\), and complex-linear forms \(\ell_j\) on the parameters of \(P\), with
the following property.

Let \(E\) be a function such that \(\lambda \mapsto E(\lambda, g)\) is meromorphic in coordinates
on a domain \(D\) for every \(g\), and \(E(\lambda)\) equals the relative Eisenstein series of
\(\varphi\) twisted by \(\lambda\) for \(K\) on a sufficiently regular intrinsic chamber. Let
\(E'_j\) be functions meromorphic in coordinates on domains \(D'_j\) such that, on a common
sufficiently regular intrinsic chamber, the relative series of each \(v_j\) twisted for \(L\)
is absolutely summable and equals \(E'_j(\lambda)\). Then for \(\lambda \in D \cap \bigcap_j D'_j\)
and every \(g\),
\[
E(\lambda, g\,b) = \sum_j e^{\ell_j(\lambda)}\, E'_j(\lambda, g).
\]

## Proof

`relativeEisensteinCompactChange` gives \(b\), the cut forms \(v_j\) and the linear forms
\(\ell_j\), together with the identity of the defining relative sums, with absolute
summability, on a regular chamber. The intrinsic nested parameter equivalence identifies the
parameters of the relative series with those of the parabolic inside the Levi, and in these
coordinates the regular chamber for the larger of the two thresholds is open and nonempty. On
it the defining sums agree with \(E\) and the \(E'_j\), so the identity holds there. The finite
sum of the \(E'_j\) multiplied by the entire scalar factors \(e^{\ell_j(\lambda)}\) is meromorphic
on \(\bigcap_j D'_j\). The meromorphic identity principle extends the identity to every point of
\(D \cap \bigcap_j D'_j\).

## Source

For the relative Eisenstein series used on the Levi in Lapid's Proposition 5 (*On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13, 2011,
§§6–7, printed pp. 323–324), the compact in the integral is fixed. The change of compact is a
derived construction that allows the slices to be taken at a reference compact.
