# From stage components to open components of the union

`Langlands.IndSchemePresentation.geometricComponents` proves
`GeometricComponentsStatement`. A finite type stage over a field is a
Noetherian scheme. The topology on its rational points is induced by a
map to its Noetherian underlying space, so the rational point space is
Noetherian as well. Its connected components are therefore open by
`Langlands.AlgebraicGeometry.isOpen_connectedComponent_of_noetherianSpace`
from `Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof`.

Relate two points if they lift to one connected component of a common
stage. A transition is continuous on rational points by the definition of
the induced topology and continuity of the scheme morphism. A witness at
stage $m$ therefore gives a witness at every later stage. To compose two
witnesses, move both to the larger stage. Injectivity of its map on points
identifies the intermediate lifts there, proving transitivity. Symmetry
comes from symmetry of component membership, and exhaustion gives reflexivity.

Every union of classes of this relation is open in the final topology.
Indeed, its inverse image at each stage contains the whole open component
of every point it contains. Thus each class and its complement are open.
The class of $x$ contains the connected component of $x$ since it is
clopen. Conversely the maps from stages into the final space are continuous,
so a common stage component maps into a single component of the union.
