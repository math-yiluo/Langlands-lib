# Local defect in split invariant coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.7, pp. 102–103,
expresses the local defect in terms of the discriminant and monodromy.
This formulation of the bound of Proposition 5.7.1 uses a single jet
level for defects up to a prescribed bound. It allows a geometric point
of jet space with a larger field of definition, as needed when the point
on the curve varies in Proposition 5.7.2.

Fix a reduced root datum with character lattice $X$ of rank $n$. Let
$K\to\Omega$ be a field extension. A choice $F$ of homogeneous generators
over $K$ and a choice $G$ over $\Omega$ satisfy `CompatibleGenerators` if
in every integral basis the polynomials for $G$ are obtained by mapping
the coefficients of those for $F$. For an $n$-tuple $a$ of power series
over $\Omega$, `invariantArc G a` is the evaluation homomorphism on
invariant functions obtained by assigning the coordinates $a$ to $G$.

`HasSplitDefect φ F a i` requires compatible generators $G$, nonvanishing
of the discriminant as a power series, and a geometric cameral lift of the
generic point with free orbit and

$$
 2i + c = \operatorname{ord}_t D(a).
$$

Here $c$ is `Local.cameralConductor`, the rank defect of the fixed
subspace of the image of the monodromy on the split toral Lie algebra.
The lift and the discriminant are taken over $\Omega$. The nonvanishing
condition allows the discriminant to vanish at the closed point of the disc.

`LocalBoundStatement` assumes algebraically closed $K$ and $\Omega$ and
`GoodCharacteristic K b` for the chosen base $b$. If $0<i\le d$ and
`HasSplitDefect φ F a i` holds, the image in the affine jet scheme over
$K$ of the length $2(d+n)+1$ jet of $a$ has coheight at least $i+1$.
The choice of length uses the strict bound in Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Theorem 8.2.2, p. 19, and the
bound $c\le n$. The identification of $i$ with the dimension of a local
Picard affine part is a separate comparison.
