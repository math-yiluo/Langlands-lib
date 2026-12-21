# Detecting a symmetric orbit by Tate duality

The quadratic factors in the splitting invariant calculation of
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, pp. 7–8, are indexed by symmetric orbits
with a nontrivial dual value. This module gives a sufficient criterion
for such a value to detect the [coroot product](RootOrbitCoroot.md).

Suppose a Galois element takes a cocharacter $y$ of a torus $T$ to $-y$.
Its coinvariant class `reversedClass` is killed by two since $[y]=[-y]$.
`descendedTate_reversed` takes the inverse image of this torsion class in
$H^1(F,T)$ under the [local class map](../LocalDuality/TorusDuality.md).
The class map and the [Tate pairing](DescendedTorusPairing.md) compute
the same cup value, so a fixed dual point $s$ pairs with that class by
$s(y)$.

`KernelTorusMap.precomp` allows an equivariant homomorphism from the
geometric points of $T$ into a group of coefficients. On first cohomology
`character_precomp` follows by applying both sides to a cocycle. Thus if
the pulled back character agrees with Tate pairing against $s$, then
$s(y) \ne 1$ implies that the original character is nontrivial.

`RootOrbitUnits.Coroot.pair_product_of_reversed` applies this to the
norm-one tuples. It requires the homomorphism on geometric points, the
dual projection, adjointness of these maps for the two pairings, and a
reversed cocharacter with nontrivial projected value. Adjointness gives
the required restriction, and the coroot formula now gives the character
of the fixed field with kernel the quadratic norms.
