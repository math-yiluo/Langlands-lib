# Continuity of characters tested by cocharacter norms

Let $F$ be a nonarchimedean local field and $K/F$ a finite Galois
extension with its module topology and continuous ring operations. Let
$T$ be an affine commutative group scheme locally of finite type over $F$
split as a torus over $K$. On actual affine points `torusNorm` is the
[Galois norm](../../GroupScheme/GaloisPointNorm.md) after the base change
comparison from $T_K(K)$ to $T(K)$.

`torusNorm_apply` identifies this homomorphism with the map on points
of the algebraic norm after the inverse of the [Weil restriction
comparison](../../GroupScheme/AffineWeilRestrictionTopology.md). It uses
the [rational norm identity](../../GroupScheme/Torus/GaloisNormRational.md).
The comparison is a homeomorphism and maps of affine schemes induce
continuous maps on points. The algebraic norm is
[smooth](../../GroupScheme/Torus/GaloisNormSmoothnessProof.md), so its
map on rational points is [open](../../AlgebraicGeometry/PointTopology/SmoothOpenMapProof.md).
Transporting this through the rational-to-affine point homeomorphisms
proves `torusNorm_continuous_open`.

Suppose $r:\ker q\to K^\times$ is a quotient map. For an abstract
complex character $\chi$ of $T(F)$, `continuous_iff_normProbe` gives
$$
 \chi\text{ is continuous}\quad\Longleftrightarrow\quad
 \forall\nu\in X_*(T_K),\quad
 n\longmapsto \chi(N_{K/F}(\nu(r(n))))\text{ is continuous}.
$$
Indeed, [evaluation of a cocharacter](../Weighted/ScalarCocharacterPoints.md)
identifies the [norm probes](FiniteOrdinary.md) with the composites
through the split torus. The forward direction follows by continuity.
For the converse, descend along $r$ and use the [product decomposition](SplitCharacters.md)
of split torus points into cocharacter values with continuous unit
coordinates. This proves continuity of $\chi\circ N_{K/F}$. Since the
norm is continuous and open, it maps the neighbourhood filter at the
identity to the neighbourhood filter at the identity. Thus $\chi$ is
continuous there and hence everywhere.
