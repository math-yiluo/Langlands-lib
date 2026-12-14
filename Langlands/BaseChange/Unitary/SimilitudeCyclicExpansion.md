# Trace expansion for the upper cyclic extension

`PrincipalSeries.CyclicBorelAction.restrictionGenerator` takes the action of the distinguished cyclic generator on a semidirect product representation. The multiplication rule gives the intertwining identity for its restriction and the order relation gives periodicity.

For an irreducible representation of the upper cyclic extension with admissible restriction, `cyclicExpansion_or_zero` implements the case distinction for Labesse (1990), Proposition 9, pp. 526–528. It assumes the matrix root, weight, separation and spherical function hypotheses of the twisted expansion and the normalization on hyperspecial invariants for irreducible restriction.

* A reducible restriction has identically zero twisted distribution by cyclic restriction vanishing.
* For irreducible restriction without Iwahori invariants the spherical value and all jointly regular elementary values vanish.
* With irreducible restriction and nonzero Iwahori invariants, the generator realizes the twisted expansion with the prescribed Satake value.
