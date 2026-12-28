# A quotient presentation of real torus points

Let $T$ be a real torus, $K$ an algebraic closure of $\mathbb R$ and
$\sigma$ the image of $j$ in $\operatorname{Gal}(K/\mathbb R)$.
Write $Y=X_*(T_K)$ for its cocharacter lattice. The subgroup `realFixed`
is $Y^\sigma$, written multiplicatively. The map `realPresentation` is

$$
Y^\sigma\times T(K)\longrightarrow T(\mathbb R),\qquad
(m,y)\longmapsto m(-1)\,N_{K/\mathbb R}(y).
$$

The real points here are affine points over the base field. After extension
of scalars by `realExtend`, the two factors agree with `realSign` and
`realNorm` of [RealSigns](RealSigns.md). The sign descends because $1$ and
$\sigma$ exhaust the Galois group. Surjectivity follows by transporting
`realTorusNormRepresentatives` to these coordinates.

## Quotient topology

`realPresentation_quotient` gives the quotient map property for the discrete
topology on the fixed lattice and the usual point topologies, using the
real module topology on $K$. The continuity of the norm follows by comparing
`GaloisNorm.rationalNormContinuousHom` with its affine realization. The
fixed lattice is countable by the perfect pairing with the finite free
character lattice of the split torus. A finite product of copies of
$\mathbb C^\times$ maps continuously onto $T(K)$ by `split_points_prod`.
Consequently the source is a $\sigma$-compact topological group. The real
points form a locally compact Hausdorff group by the affine point theorems.
The open mapping theorem now applies to the continuous surjection.

This presentation is derived from the real norm representatives and the
split torus coordinates to test continuity of descended characters.
