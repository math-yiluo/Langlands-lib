# Rational points of a torus over a finite field

`Langlands.GroupScheme.TorusOrderStatement` gives the following target. Let
$k$ be a field of $q$ elements, $K/k$ a finite Galois extension and $T$ a
commutative group scheme over $k$ whose underlying group scheme becomes a
split torus over $K$. On $X = X^*(T_K)$ let $F$ be the action of the
automorphism $x \mapsto x^q$ through
[`characterLattice.galoisRepresentation`](../Torus/LatticeGalois.md).
Then

$$
\# T(k) = |\det_{\mathbb Z}(q\,\mathrm{id}_X - F)|.
$$

The left side counts points over the identity test scheme. The right side
uses the integral lattice, including the rank-zero case. No choice of a
basis or of a minimal splitting extension is required.

This is an internal consequence of the [descent of prescribed character
values](../Torus/EquivariantCharacterValueDescent.md) and finite abelian
duality. Indeed, equivariance of a homomorphism from $X$ to $K^\times$
means it kills $(q-F)X$. The quotient has exponent dividing
$\# K-1$, so its dual in $K^\times$ has the same order. The determinant
computes that index. This expresses the torus factor of a rational Borel
in terms of Frobenius for the [semisimple order estimate](SemisimpleOrderEstimate.md).
