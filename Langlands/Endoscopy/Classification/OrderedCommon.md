# Common regular equations on a measured ordered Levi

Work with a characteristic-zero nonarchimedean local field $F$ in the same universe as the local groups. Let `O` be the full ordered lists for one Levi and `L` a realization by `Orbital.LeviRows` over $F$. Write $l$ for `L.entry.m`, $m$ for the ambient `Orbital.Datum` and $W$ for a specified `AuxiliaryLevi m.E l.E`.

A parameter of `L.common m W` is a strongly regular point $p$ of the auxiliary Levi that belongs to the Levi matching rows, is in the domain of the ambient regular map of $W$, and maps to an ambient matching row. These are precisely `W.commonRows m.N l.N` from `SimultaneousTransfer.RegularDetection`. The maps `L.lower` and `L.upper` give the Levi and ambient matching parameters. The latter is determined by `W.up.ambient` since membership in its domain is a proposition. No selection among the rational representatives of a stable class enters this map.

All three ordered lists are taken verbatim from `O` at the row determined by `L.classes.row` and the lower parameter. Distinct points may read the same lists. The construction leaves the original parameters, representatives and their multiplicities available for calculations on the full Levi.

`CommonMatchesStatement` asserts that the equations on these common rows are equivalent to `O.Matches` for every source test and every test on the product of the two full target groups. It concerns the matching relation only. It does not assert that a Levi-regular point is necessarily ambient regular. For example, in a diagonal torus Levi of $\mathrm{SL}_2$ the identity has the full ambient centralizer.

The use of ambient-regular parameters follows the regularity requirement in Hiraga, *On functoriality of Zelevinski involutions*, Lemma 5.2, p. 1637. The equivalence here is an internal consequence of solvability and the measured comparison supplied by `LeviRows`, together with `stableLocal` and `commonDensity`. Equality of the stable target sums for two tests on a dense set extends to the full matching locus. This is why one can restrict the calculation of Levi descent without changing the full matching test in ordered lifting.
