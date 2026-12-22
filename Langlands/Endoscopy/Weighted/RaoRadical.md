# Filtered exponential coordinates and Haar measure on the outer radical

Arthur, *The local behaviour of weighted orbital integrals*, §6, pp. 250–251,
uses coordinates on a unipotent radical in addition to the coordinates
on the Levi orbit. For the shift argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195, the [compact chart](RaoChart.md) needs a product Haar
measure in a single vector space. This file states a derived result
that gives the measure and records the group law needed to invert
[the radical substitution](RadicalChange.md). It does not give a proof.

## The filtered group law

Let $R$ be a [radical orbit](RadicalTerms.md) over a characteristic-zero
nonarchimedean local field $F$ with topological group law on the ambient
rational points. Write $N$ for its rational radical, $L$ for the rational
Levi, $V=F^n$ and $v:V\to\operatorname{Lie}(G)(F)$ for the linear map
specified by the basis of `radicalSpace` in $R$.

`RaoRadicalStatement` gives a homeomorphism $E:V\to N$ satisfying
`RadicalOrbit.FilteredExp`. Thus $E(x)$ represents the exponential of
$v(x)$ in [the matrix series graph](LocalExponential.md), and
$E(-x)=E(x)^{-1}$. The coordinates of $m(x,y)=E^{-1}(E(x)E(y))$ are
polynomials. There is a common integer $d$ such that for each $g\in L$
one can choose a linear map $A$ and a decreasing family of subspaces
$W_i$ with $W_0=V$, $W_d=0$, $A W_i=W_i$ and
$$
 v(Ax)=\operatorname{Ad}(g^{-1})v(x),\qquad E(Ax)=g^{-1}E(x)g,
$$
$$
 m(x+s,y+t)-m(x,y)-(s+t)\in W_{i+1}\qquad(s,t\in W_i).
$$
Only the length bound has to be uniform in $g$. In a faithful
unitriangular representation the exponential and logarithm are finite
matrix polynomials. The [unitriangular construction](../../GroupScheme/Unipotent/ExponentialCoordinates.md)
provides a flag for an automorphism with length bounded by the fixed
matrix size. A linear change of basis preserves the perturbation formula.

## Combining the variables

For any finite $\alpha,\beta$ there is a measurable equivalence $e$ with
continuous forward and inverse maps from $(F^\alpha\times F^\beta)\times N$
to the vector space indexed by $(\alpha\sqcup\beta)\sqcup\{0,\ldots,n-1\}$.
The three blocks of $e((x,y),E(z))$ are $x,y,z$. For any additive Haar
measures $dx,\tau$ on the first two blocks and any sigma-finite Haar
measure $du$ on $N$, $e$ carries $(dx\times\tau)\times du$ to an additive
Haar measure $dz$ on this vector space. Indeed, in the last block,
translation by a fixed vector has identity linear part along the flag.
This is the determinant-one case of the [filtered change of variables](../SimultaneousTransfer/FilteredJacobian.md).
The output $dz$ absorbs the input normalizations, including the choice
of mass on a zero-dimensional block.
