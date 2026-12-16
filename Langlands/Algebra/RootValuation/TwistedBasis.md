# Eigenspace coordinates for a twisted Cartan lattice

This module states the coordinate decomposition of Goresky, Kottwitz and
MacPherson, *Codimensions of root valuation strata*, §4.3, p. 7, and the
numerical lattice term in Lemma 8.2.1, equation (8.2.2), p. 18 of the
supplied preprint. The statements concern the linear action on the Cartan
space. The Weyl group application takes the action induced by the integral
lattice and uses the order of the acting element as the period.

## Coordinates

Let $w$ be a linear automorphism of a finite dimensional space $V$ over a
field $k$. Take a positive period $\ell$ and a primitive $\ell$-th root of
unity $\zeta$ in $k$. A `TwistedBasis` has a basis $b_i$ indexed by
`Fin n` and integers $0\le s_i<\ell$ with $\zeta^{s_i}w b_i=b_i$.
Thus the sign convention agrees with `weightSpace`. With base parameter
$t=u^\ell$, `TwistedBasis.expand` gives the successive coefficients in $u$ of
\[
   \sum_i b_i u^{s_i} x_i(u^\ell), \qquad x_i\in k[[t]].
\]
Only the indices with $s_i=j\bmod\ell$ occur in degree $j$, and the relevant
coefficient of $x_i$ is in degree $\lfloor j/\ell\rfloor$.

`TwistedBasisStatement` assumes $w^\ell=1$ and $n=\dim_k V$. It states the
existence of such a basis and, for every choice, injectivity of expansion
with image `twistedArcs w ζ`. Equality of the input jets of length $N$ is
equivalent to equality of the output coefficients in degrees below $\ell N$.
The decomposition reflects the factorization of $X^\ell-1$ into distinct
linear factors over $k$.

## Lattice term

`TwistedIndexStatement` takes a twisted basis and an ordinary basis in which
$w$ is the image in $k$ of an integral matrix $M$ satisfying $M^\ell=1$.
It states
\[
    2\sum_i s_i=\ell\big(\dim V-\dim V^w\big).
\]
The left side is twice the sum of the exponents of the diagonal factors
$u^{s_i}$ in the coordinate description. They account for the index in
(8.2.2). The integral model explains the inverse pairing of eigenvalues.
Over the rationals, summing the ordinary scalar product over the powers of
$M$ gives an invariant positive definite form. Thus $M$ and $M^{-1}$ have
the same characteristic polynomial, an integral identity that passes to
$k$. Inverse eigenvalues then have the same multiplicity. A nonzero shift
$s$ pairs with $\ell-s$, and the shift zero counts the fixed space. This
numerical statement concerns the lattice contribution alone.
