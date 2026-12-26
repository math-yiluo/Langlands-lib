# Geometric matching in a pinned rational Levi

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.1,
p. 147, and §5.4, pp. 151–152, first tests compactness, then works
with the torsion part of the compact argument and its neutral
centralizer. This module gives the corresponding alternatives in the
pinned Levi chart. It concerns the main transferred sum.

## Original coordinates

Fix `J : PinnedLevi T E` and `C : Correction L`. In particular `T`
uses the actual twisted unit, and `C` gives the corrected origin and
central cocycle. A `GeometricTarget` supplies the endoscopic coordinate
of the original arguments, rationality for this cocycle, the geometric
torus equation for each positive diagram test, and the full centralizer
conditions of `RegularDiagramFibre` at represented arguments. The last
condition is on a lift in the reference tori. It requires no rational
frame. The map `geometric` uses `J.coordinates C.compatible` for the
rational twisted Levi. The map `target` recovers the frames by applying
`GeometricLevi.diagram` to the two centralizer conditions, using the
geometric class theorem and the diagram existence hypothesis.

The additional proposition `Row` describes the original indexing at one
argument. A geometric match must occur in the indexed locus and pass
some diagram test. Its neutral subgroup must be the rational pullback
of a geometric torus part, transported by the given Levi isomorphism.
The reverse inclusion of loci follows from `GeometricLevi.locus_subset`.
Thus `locus` identifies the sets and `model` uses `DiagramLevi.rowModel_iff`
to construct the row model under diagram removal and existence. This
does not presuppose a parametrization by Lie classes.

## Alternatives

`noncompact` obtains the topological group and separation properties
from the pinned decomposition. The common power comparison in the
geometric coordinates excludes an intersection with the ambient unit
for every conjugate of every rational geometric match. The individual
unit integrals and the transferred sum vanish.

`compact` uses a regular lift at the specified argument and the Jordan
statement to produce a commuting decomposition. If the torsion locus
is empty, `GeometricLevi.empty_of_no_diagram` gives emptiness already
for the geometric matches in the rational Levi, emptiness of the
indexed row and its representative type, and vanishing of the coefficient
row and transferred sum. Otherwise `DiagramJordan.alternatives` tests
the neutral centralizers in the rational part of the geometric class.
Either the class is ramified in the sense of `RamifiedClass`, or one
gets a rational conjugate with integral torsion part and unchanged
diagram locus. In the latter case rationality of this part follows by
removing the fixed unipotent factor. The unramified diagram statement
then supplies an actual diagram there.

The compact argument is conditional on Jordan decomposition, Weyl
lifting, removal, existence and the unramified diagram statement. It
uses `DiagramJordan.Coordinates` for neutral centralizers admitting
an unramified model, the reference pinning and fixed regular direction,
and the separate `WaldspurgerGroupBound` hypotheses for the two groups
`D.G` and `D.H`. It gives no implication between these bounds and makes
no vanishing claim in the ramified branch. Neither alternative uses
`Row` or an assumed count of rational classes.
