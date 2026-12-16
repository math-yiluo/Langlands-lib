# The root discriminant of `GL_r` and the discriminant of a polynomial

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.10, p. 20, defines the discriminant function \(D\) on
\(\mathfrak t\) as the product of all roots; it is invariant under the Weyl
group and so is a function on \(\mathfrak c\). In §3.6.3, p. 46, for
\(G=\mathrm{GL}_r\) the integer \(d_{\bar v}(a)=\operatorname{val}_{\bar v}(D(a))\)
is compared, through Serre's *Corps locaux* III.3 Proposition 5 and III.6
Corollary 1, with the discriminant of the spectral algebra. That comparison
uses the classical identity between \(D\) for \(\mathrm{GL}_r\) and the
discriminant of the characteristic polynomial. This file states that identity
at diagonal points.

## Statement

`Langlands.Ngo.LinearSpringer.RootDiscriminantStatement` asserts: for every
field \(k\), every \(r\in\mathbb N\), every field \(S\) and every
\(z\colon\{0,\dots,r-1\}\to S\),
\[
  D(\operatorname{diag}(z))=\prod_{i}\prod_{j\ne i}(z_i-z_j)
  =(-1)^{r(r-1)/2}\,\operatorname{disc}\Bigl(\prod_i (X-z_i)\Bigr).
\]
Here \(D\) is `rootDiscriminant S (GroupScheme.GeneralLinear.rootDatum (Fin r) k)`
of `Langlands.Ngo.ToralQuotient`, an element of the Weyl invariants of
`toralAlgebra S (diagonalCharacters k r)`; its underlying polynomial is
evaluated by `diagonalEvaluation k r z` of
`Langlands.Ngo.LinearSpringer.DiagonalEvaluation`. The discriminant is
Mathlib's `Polynomial.discr`, defined from the determinant of
`Polynomial.sylvesterDeriv` and normalized so that
\(\operatorname{disc}(X^2+bX+c)=b^2-4c\). In the Lean statement \(r(r-1)/2\) is
natural-number division, which is exact here.

The two equalities are stated as a conjunction. The inner product runs over the
complement of \(\{i\}\) in `Finset (Fin r)`. For \(r\le 1\) all three
quantities are \(1\).

## Mathematical justification

The roots of the root datum `GeneralLinear.rootDatum (Fin r) k` are indexed by
the ordered pairs \((i,j)\) with \(i\ne j\) and have coordinates \(e_i-e_j\)
(`characterCoordEquiv_rootDatum_root`). By `rootDiscriminant_val`, \(D\) is the
product of `toralLinear S` of all roots, and the evaluation sends the root
\((i,j)\) to \(z_i-z_j\). This gives the first equality.

For the second, let \(f=\prod_i(X-z_i)\), which is monic of degree \(r\). Its
derivative at \(z_i\) is \(f'(z_i)=\prod_{j\ne i}(z_i-z_j)\), so the resultant
of \(f\) and \(f'\) is \(\prod_i f'(z_i)=\prod_i\prod_{j\ne i}(z_i-z_j)\). By
Mathlib's `Polynomial.resultant_deriv` this resultant equals
\((-1)^{r(r-1)/2}\operatorname{disc}(f)\) when \(r>0\). Pairing \((i,j)\) with
\((j,i)\) also gives the classical form
\(\prod_i\prod_{j\ne i}(z_i-z_j)=(-1)^{r(r-1)/2}\prod_{i<j}(z_i-z_j)^2\).

## Scope

The file states the identity and does not prove it. It evaluates \(D\) only at
diagonal points over a field. It does not identify the Weyl invariants of the
toral algebra of \(\mathrm{GL}_r\) with the polynomial ring in the coefficients
of the characteristic polynomial (Chevalley's theorem for \(\mathrm{GL}_r\)).
Over a field over which the characteristic polynomial of a matrix splits, the
statement gives \(D\) at a diagonalization of that matrix, which is how
\(d_{\bar v}(a)\) becomes the valuation of the discriminant of the
characteristic polynomial.
