# The map to the fixed group on a marked cameral component

`FixedComponentComparisonStatement` isolates the geometric construction
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.2,
Lemma 4.8.4 and §4.9.1 (printed pp. 68–69). The statement is derived
from the description of the normalized torus using a component of the
split cameral cover and its stabilizer. It concerns the comparison of
group schemes on the curve that precedes the Picard kernel calculation.

Let the curve be smooth, proper and geometrically connected of relative
dimension one over a field of good characteristic for the reduced root
datum. Fix a toral twist, a finite étale representative of the outer
torsor with its universal section, a regular cameral evaluation and a
compatible group dilation. Twist by a line bundle and suppose the resulting
commutative group scheme is smooth and affine over the twisted base.
Consider a parameter on the curve over an algebraically closed extension
with nonempty regular open.

The statement asks for an evaluation on the entire geometric curve that
extends `cameralLineChart` and respects the Weyl and outer deck action.
The same evaluation must work for every marked split component over a
regular point. For such a component the projection satisfies
`ComponentDeck.CurveProperties`, and restriction of scalars of units
along the projection has a smooth affine model. In a basis of
cocharacters, take the corresponding power of this model and let the
component stabilizer act through deck transformations and the lattice
action. Write \(H\) for its scheme of fixed points.

The comparison is the map `SplitComponent.fixedMap` from the specialized
centralizer \(J\) to \(H\) induced by the chosen evaluation. Its composite
with the fixed subgroup inclusion has the prescribed chart coordinates,
and its restriction to the regular open is an isomorphism. Both groups
are affine over the curve, and \(J\) is smooth. Smoothness of \(H\) is
asserted when the stabilizer order is invertible. Separately, if the
stabilizer fixed subgroup of the split torus over the geometric field
is finite and formally unramified, the sections of \(H\) on families of
the curve are represented by a finite étale group scheme over that field.
