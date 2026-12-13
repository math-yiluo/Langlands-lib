# A discrete series paired with itself

For an irreducible discrete series $\pi$ on an inner type group with
$G={}^0G$, take a Haar measure $\mu$ on ${}^0G$ and a nonzero $K$-finite
vector $x$. The scalar `diagonalSchurFactor R μ π x` is

$$
  D_x = \frac{\int |\langle x,\pi(g)x\rangle|^2\,d\mu(g)}{\langle x,x\rangle^2}.
$$

`discreteSeries_diagonal_pairing` proves $D_x\ne 0$ and, for every $K$-finite $y$,

$$
 \int \langle x,\pi(g^{-1})x\rangle\langle y,\pi(g)y\rangle\,d\mu(g)
 = D_x |\langle y,x\rangle|^2.
$$

This is the diagonal specialization of Schur orthogonality in N. R. Wallach,
*Real Reductive Groups I* (1988), §1.3.3, printed pp. 23–24. The normalization
uses a single vector so the formula needs no prior formal degree construction.

Write $I(a,b,c,d)$ for the integral of `pairingIntegrand`, the product of
$\langle a,\pi(g)b\rangle$ and $\langle\pi(g)c,d\rangle$.
`pairingIntegrand_integral_scalar` represents the invariant form in $b,c$
by an endomorphism of the Harish-Chandra module using admissibility. Its
infinitesimal invariance on the real Lie algebra extends to the complex span.
Schur's lemma makes the endomorphism scalar. `discreteSeries_pairing_scalar`
applies this to the restriction to ${}^0G$, using the full slice for
irreducibility and Hölder's inequality for integrability. This gives
$I(a,b,c,d)=k(a,d)\langle c,b\rangle$.

Inversion invariance and unitarity give $I(y,x,x,x)=I(x,x,y,x)$, determining
$k(y,x)$ from $k(x,x)$. The integral $I(x,x,x,x)$ is strictly positive by
continuity and the value at the identity. Substitution in $I(y,y,x,x)$ gives
the asserted formula.
