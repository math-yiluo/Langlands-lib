# Images of cylinders of constant Jacobian order

This is a finite-jet consequence of Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Proposition 10.4.1 and Lemma
10.5.1, pp. 20–24. It isolates the dimension argument for the image of
a twisted Cartan stratum in Theorem 8.2.2(1–2), p. 19.

Let $f$ be a polynomial self-map of affine space over $k[[t]]$ with
finitely many coordinates. Fix $N>2e$. Let $S$ be a cylinder at level
$N-e$ with locally closed jet locus $Z$ at level $N$. Suppose the
Jacobian determinant has order $e$ everywhere on $S$, and each output
arc has only finitely many inverse images in $S$.

`CylinderFibresStatement` says that for every rational output jet the
rational jets of $Z$ over it form a finite union of translates of
$e$-dimensional linear spaces, allowing the empty union. This applies
over any field.

`CylinderImageStatement` assumes in addition that $k$ is algebraically
closed and $Z$ is irreducible. It asserts that $f(S)$ is a cylinder at
level $N$ and is detected there by the scheme point image $W=f_N(Z)$.
This image is constructible and irreducible and satisfies

$$
 \operatorname{codim} W = \operatorname{codim} Z + e.
$$

Both codimensions are infima of coheights of scheme points. Local
closedness of $W$ requires a separate argument in applications.
