# Multiplication of spectral polynomials in the star sign

This module derives the sign calculation for joining blocks directly
from `kpStarSignFactor` and `BlockStar.tensor_symbol`. Work over a
nonarchimedean local field \(F\) of characteristic zero and write
\(S_Q(a)=(-1)^{\deg Q}Q(-a)\).

`Good P` requires monicity and \(a\ne0\), \(S_P(a)\ne0\) for each
root \(a\) in an algebraic closure. For monic \(P,Q\), goodness of
\(PQ\) implies goodness of each factor by multiplicativity of the shift.
By embedding each root field in the algebraic closure we also get
nonvanishing at the tautological roots. In particular all mixed shifts
\(S_q(a)\) with \(a\) from a factor of \(P\) and \(q\) a factor of
\(Q\) are nonzero, since they occur in the product giving \(S_{PQ}(a)\).

## Contributions of the root fields

For each normalized irreducible factor \(p\) of \(P\), write \(a\)
for its tautological root. Its contribution to `factors P` is
\[
 \left(a,\frac{S_P(a)}{2a}\right)_{F[a]} .
\]
Replacing \(P\) by \(PQ\) multiplies this by the product of
`mixed p q`, namely \((a,S_q(a))_{F[a]}\), over factors \(q\) of
\(Q\). Thus `factors_mul` gives both original sign products times
the two mixed products \(M(P,Q)\) and \(M(Q,P)\), one in each direction.
For each pair \(p,q\) the two-field identity combines the two mixed
symbols and \((-1,\operatorname{sumNorm}(p,q))_F\) into the quadratic
symbol of the two root norms. Multiplying and using bimultiplicativity,
`mixedProd_eq` gives
\[
 M(P,Q)M(Q,P)(-1,\operatorname{cross}(P,Q))_F
 = (\operatorname{detRoots}(P),\operatorname{detRoots}(Q))_F .
\]
All factor products count multiplicities.

## Recovering the full sign

`Spectral P d u` records that \(P\) is monic, its root product is
\(d\in F^\times\), and there is a nonzero \(R\in F\) mapping to the
product of root sums over unordered pairs of occurrences, with
\(u=\operatorname{factors}(P)(-1,R)_F\). The sign is unique by
injectivity into the algebraic closure. For two such data with witnesses
\(R,S\) and good product \(PQ\), `pairs_add` and `map_cross` give the
witness \(RS\operatorname{cross}(P,Q)\). The preceding identity now
yields `Spectral.mul`, with determinant \(de\) and sign \(uv(d,e)_F\).
Starting with the constant polynomial one, `spectral_prod` inducts over
a finite set. Each insertion contributes the symbols of the new
determinant against all previous ones, giving the product over pairs.
