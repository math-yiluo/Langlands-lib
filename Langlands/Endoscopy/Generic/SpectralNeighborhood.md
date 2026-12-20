# Invariant neighborhoods with small characteristic roots

`SpectralNeighborhoodStatement` supplies the neighborhood for the spectral
separation condition used in `TwistedSeparationStatement` and
`InvolutionDescentStatement`. It is a coefficient criterion for the
small-eigenvalue restriction in Varma, *On descent and the generic packet
conjecture*, Condition 3.4 and Lemma 3.5, pp. 119–120, and the determinant
comparison in §4.3, p. 131.

Let $H$ be a group with a topology, $F$ an ultrametric normed field and
$\rho$ a continuous monoid homomorphism from $H$ into a finite square
matrix algebra over $F$. For every $\varepsilon>0$ there is a clopen
conjugation-invariant subset $V$ of $H$ containing $1$ and every $m$ with
$\rho(m)-1$ nilpotent. In any ultrametric normed extension of $F$, each
characteristic root $z$ of $\rho(m)$ for $m\in V$ satisfies
$\|z-1\|<\varepsilon$.

The same $V$ works for all extensions in the specified universe. No
faithfulness or semisimplicity assumption is needed. In characteristic zero
one can take $\varepsilon=\|2\|$ for twisted descent under an involution.
