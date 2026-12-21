# Weights and derivatives of adjoint orbit coordinates

For a homomorphism $j:H\to G$ of affine groups over $k$, let
$X\in\operatorname{Lie}(G)$ and fix natural linear coordinates $c$ on the
Lie functor of $G$. The function `Orbit.coord` is coordinate $i$ of

$$u\longmapsto \operatorname{Ad}(j(u))X$$

at the universal point of $H$. The [universal point](../../GroupScheme/Rational/CharacterUnits.md)
identifies it with a regular function. The proof of `eval_coord` first
commutes the coordinates and the adjoint action with arbitrary coefficient
change, using `adjoint_naturality` and `lieKernelMapLinear_base`. It then
specializes the coefficient map to evaluation at a point. `eval_coord_base`
uses that scalar extension from $k$ to itself is the identity.

## Derivative at the identity

In `snd_coord`, evaluate the function on the dual-number point of
$z\in\operatorname{Lie}(H)$. In matrix coordinates the input $X$ has
constant entries, so the second component of the product is the matrix of
second components applied to the original vector. The [adjoint differential
formula](../../GroupScheme/Lie/AdjointTangentBracket.md)
`Lie.adjointDifferentialLieHom_apply_bracket` identifies this vector with
$[dj(z),X]$ in the chosen coordinates. This fixes the order of the bracket.

## Homogeneous coordinates

For a cocharacter $\chi$ of $H$ use a [homogeneous Lie
basis](../../GroupScheme/Lie/HomogeneousCoordinates.md) for the conjugation
action through $j$. If $X$ has weight $d$ and basis coordinate $i$ has
weight $m$, then `eigen_coord` says its orbit function has weight $m-d$.
Indeed the action of $j(\chi(t)^{-1})$ on $X$ contributes $t^{-d}$,
and `HomogeneousLieBasis.differential_coordinates` gives the factor $t^m$
on the output. The character computation works over every coefficient
algebra, including when $k$ is finite.

Finally, `mem_of_coord` expands a vector in the basis over $k$. When all
coordinates below $N$ vanish, each surviving summand belongs to an adjoint
weight space indexed by an integer at least $N$. Their sum belongs to the
filtration `weightsFrom` of the [triangular orbit criterion](TriangularOrbit.md).
