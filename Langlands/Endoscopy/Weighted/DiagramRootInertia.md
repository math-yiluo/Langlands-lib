# Inertia and the two signs of a restricted root

For the [root chart](DiagramRootChart.md), `Reverses` says that an
automorphism of the splitting field carries a restricted root to its
negative. The action on cocharacters is by the inverse automorphism.
`InertiaSymmetric` asks for such an automorphism induced by an element
of the absolute inertia group. The splitting field is then taken normal
and embedded in the separable closure.

These are consequences of the character description of the orbits in
Mœglin–Waldspurger I.2.2, pp. 32–33, applied to the prime-to-residue-characteristic
part of the diagram in Waldspurger §5.4. On the fixed cocharacter
lattice the orbit norm restricts to the restricted root times its orbit
length. The duality in the chart therefore sends the norm character to
its negative. By Galois equivariance of character evaluation, the
reversing automorphism inverts the norm value at any rational torus point.

The product of two reversing automorphisms stabilizes the restricted root,
and each normalizes its stabilizer. In the fixed field description of the
root field this gives a well-defined automorphism `Reverses.involution`
whose square is one, independent of the chosen reversing automorphism.

If $\epsilon^n=1$ and the residue characteristic does not divide $n$,
the norm value at $\epsilon$ is also an $n$-th root of unity. Its image in
the separable closure lies in the [inertia fixed field](../../Geometry/Building/TorusFiltration/TameGalois.md)
because $n$ is a unit of the valuation ring. For an inertia-symmetric
root this value equals its own inverse, so `InertiaSymmetric.sign` gives
$1$ or $-1$ in the root field. These are the first two cases of the
[constant argument calculation](RootResidue.md).
