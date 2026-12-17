# Beauville–Laszlo patching for fppf torsors

`FppfTorsor.cartierPatchingStatement` proves
[`CartierPatchingStatement`](TorsorCartierPatch.md). For every Cartier
patch of a scheme $S$ and every affine flat group scheme $G$ locally of
finite presentation over $S$, restriction gives an equivalence from the
groupoid of fppf $G$-torsors to the groupoid of torsors on the two pieces
with an isomorphism on their specified overlap.

## The affine scheme input

The proof applies `Cartier.equivalence` to two
[consequences of the patch hypothesis](TorsorCartier/AffinePatching.md).
`Cartier.affineObjects` glues flat affine schemes on
the pieces to a flat affine scheme over $S$. `Cartier.affineArrows`
glues compatible maps from the restrictions of a flat affine scheme to
an affine scheme over $S$, uniquely.

Locally on $S$ one can choose a regular equation $t$ for the divisor.
Over such an affine open with ring $A$, the complement has ring $A[1/t]$.
The other piece has ring $B$ in which $t$ remains regular, and the
isomorphism over the divisor identifies $A/tA$ with $B/tB$. Matching
pairs of sections give the coordinate algebra of the glued affine scheme.
[Flat module patching](../CommutativeAlgebra/BeauvilleLaszlo/Flat.md)
gives flatness and the two required base changes. Conversely, for a flat
affine scheme already defined over $S$, `BeauvilleLaszlo.Patch.pullback_flat`
identifies its coordinate algebra on each such open with the algebra of
matching pairs. The universal property of this pullback gives existence
and uniqueness of maps. This argument allows arbitrary $S$ and does not
require $B$ to be flat over $A$.

## Passing to torsors

For [essential surjectivity](TorsorCartier/Equivalence.md), glue the
underlying flat affine schemes to $X$ and then glue the actions on
$G\times_S X$. Uniqueness of maps gives the action laws. The local torsor
conditions make the shear $(g,x)\mapsto(gx,x)$ an isomorphism by gluing
inverses. The two pieces cover the points of $S$, so $X\to S$ is
surjective. It is flat and affine, hence faithfully flat and quasi-compact.
Via the shear, the second projection $X\times_S X\to X$ is a base change
of $G\to S$. Thus local finite presentation descends to $X\to S$ along
itself. The Cartesian comparisons on the two pieces are equivariant and
recover the given transition on the overlap.

For full faithfulness, compatibility with the transition lets the two
local arrows glue to a unique scheme map. Its invertibility and
equivariance follow from the corresponding local properties by the same
patching of maps. No smoothness assumption on $G$ is needed.
