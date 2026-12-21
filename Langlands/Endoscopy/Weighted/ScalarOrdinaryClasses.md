# Scalar extension on the classes of ordinary Lie sums

For an ordinary local family $U$ and a regular parameter $b$,
`LocalLieFamily.scalarPeriod` is the product of the order of the finite
quotient $\Gamma$, the order of the ambient Weyl group, and the transporter
modulus of the chosen class representatives at $b$. Each factor is positive.

`LocalLieFamily.scalar_classes` compares $U$ to a family $U'$ over a finite
Galois extension $E/F$ of degree congruent to one modulo this period. The
two families use the same based action and Levi roots. Assume the Levi
groups are quasisplit and identified after scalar extension, the quotient
maps agree under restriction, and the ambient Weyl order is invertible in
$F^s$. Suppose the parameters are represented by corresponding toral vectors
under a chosen identification of the separable closures, with the original
vector regular. If the upper rational base vector is geometrically conjugate
to the extension of the lower one, there is a bijection of the two sets of
rational classes such that the chosen Levi representatives correspond up to
conjugation by rational Levi points over $E$.

The proof constructs an ordinary centralizer chart at each vector. The
Weyl unit centralizer theorem gives these charts, and the conjugate toral
chart theorem supplies their character actions. `ToralChart.scalar_range`
identifies their images. Duality of the integral lattices, with inversion of
the Galois element, gives equality of the cocharacter action images. Hence
`coinvariants_eq_iff_of_range` identifies the relations in the common
cocharacter lattice. By `GeometricLie.ordinaryKernel` each rational class
set is indexed by torsion coinvariants with a lift to the span of the Levi
coroots. `IsOrdinaryIndex.equiv` therefore gives equality of cardinalities.

Only the count is used from this index comparison. For the bijection with
rational conjugating elements, the degree condition implies coprimality to
the transporter modulus, so `GeometricLie.exists_scalar_class_equiv` applies.
No compatibility of character values is asserted here.
