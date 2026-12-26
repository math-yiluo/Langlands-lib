# Matching descent at a single integral centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4,
pp. 147–154, compares the connected centralizer of the integral torsion
point with the quasi-split barred group and then uses the same diagram
to parametrize the rational classes. Here the root data can depend on
the chosen realization of that centralizer.

Fix a pinned geometric target, a regular row, an integral representative
of its Jordan decomposition and an unramified diagram `Q` for the new
torsion factor. Fix `z : Base J Q` realizing the twisted base and action
in the original group.

`BarredCharts` uses simple systems on the two actual centralizer tori and
a `Barred` pinning as in [DiagramBarredPinning](DiagramBarredPinning.md).
It takes Lie and covering data with these outer groups, coordinates on
the original torus intertwining the twist, the fixed-torus and projection
identities, the original Borel, the parabolic lift and rational chamber
on the covering group, quasi-splitness on the second simply connected
side and the reference root regularity test at the original argument.
`reference` uses the diagram conjugation for the endoscopic cocharacters.
`centralizers` obtains both star comparisons using this choice and the
fixed-torus identity. The lower rational chamber comes from the barred
pinning, and quasi-splitness of the first centralizer follows from its
intersected integral model.

`descent_at` assumes the rational matching theorem
`DiagramMatchingClassesStatement`, the reference root norm condition,
a reference pinning, the original row conditions and a regular fibre.
The ambient bound gives the Levi bound by `bounds_of_norms`.
The fixed regular direction from the pinning and the diagram existence
and removal theorems give the row model. Applying the centralizer
construction to these charts gives the two faces and a matching.
After imposing the integral position, the comparison of faces applies
to the resulting lower face. The proof uses `z.base` in the construction
of the covering family, refines that family and extends it to all twists.

The resulting `Descent` has base equal to `z` and admits `Full` for
its own family of twists. Thus `Descent.transfer`, the parameter
uniqueness statement and the rational multiplicity formulas apply at
the same realization. Only one choice of charts at the specified `z`
is required. The construction presupposes the indicated root and
covering data and does not assert their existence for every diagram.
