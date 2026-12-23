# Matching after changing the Jordan representative

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1,
p. 147 and §5.4, pp. 151–153, uses an integral representative for the
prime-to-residue-characteristic factor before enumerating the classes
of the compact argument. `IntegralMatching` keeps a Lie parameter and a
rational Levi map for such an argument with a realization and enumeration
of the **original** regular row. The parameter may use a conjugate of the
original target. The realization and enumeration retain the original
matching representatives and component groups.

`IntegralMatching.exists_at` applies `DiagramMatchingClassesStatement` to
an `IntegralRepresentative`. It uses rationality of the conjugate and the
preserved diagram locus. Conjugating the original `RegularDiagramFibre`
gives the toral witness and, by `DiagramGeometricClassStatement`,
commutativity at every matching twisted point. The hypotheses include
the group bound, ambient unit position, row model, pinning and fixed
regular direction, an aligned unramified diagram, the quasi-split test
and the root regularity test at the conjugate. Neither of the two diagram
statements is proved here.

`IntegralMatching.average` applies the enumeration construction to the
parameter's domain and neutral subgroup conditions. It gives a finite
family of integral twists and the corresponding finite average of products
of original transfer factors and integrals. It uses
`SurvivingClasses.transferred_eq_average` and does not yet compare the
integrals or factors to those on a Lie algebra.
