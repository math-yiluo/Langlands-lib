# Common Lie representatives from a surviving twist

This module treats the matching family in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153, through the average (2) and the integral comparison preceding (3). It works in the original Lie algebra. The further realization by classes on the smaller simply connected group in (3) requires additional data.

Fix a rational frame family $V$ and a realization $U$ of its row. Assume there is a surviving twist $i$. Its representative already has integral torsion point. The torsion point of the original frame need not be integral.

* `survivor_of` covers that representative by a rational left multiple and an isotropy right multiple of a representative in any other system. The right multiple fixes the base, so the other system has a survivor as well.
* `Row.enumeration` applies `hyperspecialMatching` to each such system, using this nonemptiness in its restriction clause. It uses the group bound and the ambient unit position, and the ambient group at the compact origin is a Hausdorff topological group.
* `Row.exists_common` takes the relative comparisons from `Family.comparisons`, a numbering of the survivors and this enumeration. In the resulting `Common` data, `model k` compares the two intersected models by an integral isomorphism carrying both rational and unramified units. `target_range` identifies the embedded target with the geometric neutral group at $k$.
* `Common.vector` acts on the representatives at $i$ by the corrected relative transporter. `reps` uses `DiagramClassTransport.carry` with the geometric adjoint action and the description of rational points by Galois descent. Thus every surviving twist has the same Lie index set $V.S(i)$, possibly empty.
* `family` replaces the representatives over the surviving twists and reindexes the fibres. Its `count` gives the component divisor and the exact label multiplicities. `integral` constructs the Jordan rows using the same vectors and the same two subgroups, and `average` sums over this common index set at every twist using `SurvivingClasses.transferred_eq_average`.
