# Extending a Levi row along an integral cocharacter

In J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, pp. 146–147, the integral for one face uses a Levi factor in
an Iwasawa decomposition of a point of the covering group. Here the
ambient group is a connected reductive group over a nonarchimedean
local field with an integral model having connected reductive special
fibre. The Levi is the centralizer of the generic cocharacter attached
to an integral cocharacter of that model. The characteristic-zero
hypothesis is explicit in the descent comparison.

## Extension on the quotient

`LeviDecomposition` isolates the elementary group properties used in
this step. Write $g=f(l)uk$ with $u\in U$ and $k\in K$. The Levi
normalizes $U$, and $f(l)u\in K$ implies $f(l)\in K$. For subgroups
$S,T$ with $f(S)=T$, `extend` takes a function on $S\backslash L$
right invariant by $f^{-1}K$ to a function on $T\backslash G$.
It uses the Levi component of a chosen representative. If two
factorizations have Levi components $l,m$, then moving the unipotent
factors past $f(l^{-1}m)$ shows that $f(l^{-1}m)\in K$. Changing the
representative introduces an additional left factor from $S$.
Thus `extend_factor` evaluates the extension using any decomposition,
and `extend_right` proves right $K$-invariance. Openness of $K$ gives
local constancy on the quotient by the open quotient map. This also
gives measurability for the weights and for the orbit test of a
$K$-invariant lattice.

## Integral model

`RationalLie.cellDecomposition` obtains the three group properties
from `LeviIwasawaProof`. `CellRow` uses the rational adjoint action,
the pullback of the ambient Lie lattice, a Levi Haar measure giving
mass one to the pullback of the integral subgroup, and a family of
right invariant vertices on the Levi stabilizer quotients. The
centralizer measures and quotient measures enter through
`CellRow.row.Measures`. `CellRow.vertices` extends the vertices
using the prescribed equality of stabilizers under the Levi map.
`vertices_factor` evaluates them on products, and `measurable` uses
openness of the integral level and equivariance of the differential
to treat both the ambient and Levi integrals.

`CellRow.integrable` assumes continuity of the rational action, a
closed orbit and a locally finite quotient measure. A basis identifies
the Lie algebra with a finite product of local fields. The lattice
is compact open by `UnipotentHaar.isCompact_isOpen_lattice`, so
`CentralProjection.lieFactors` applies to the extended vertices.

`CellRow.Comparison` requires nonzero ambient discriminant, inclusion
of the Lie centralizer in the Levi, closedness of the ambient
stabilizer, equality with the image of the Levi stabilizer, and
compatibility of the normalized ambient, subgroup and quotient
measures. `Comparison.term` proves the normalized integral equality
by applying `leviDescentActual` with the extended vertices and the
same real Haar measure on both sides.

`RationalLie.CellFaceStatement` states a further existence assertion.
It asks for the data of `LieSumData.FaceData` at those same vertices,
with the specified differential, rational map, unipotent subgroup,
integral subgroup and unipotent Lie algebra. These are the intermediate
objects in the calculation of `leviDescentActual_of`. The equality of
integrals alone does not supply those witnesses. The existence
assertion is stated here without proof.
