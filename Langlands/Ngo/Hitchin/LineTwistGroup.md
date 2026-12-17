# Twisting a group scheme over a base with a scalar action

Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 56 and
§4.3.1, p. 58, uses the group over $[\mathfrak c/\mathbb G_m]$ to
obtain $J_a$ on a curve family. One can first twist both the total
space and the base by the line bundle and then pull back along $a$.
`GroupDilation.group` constructs the group scheme in this first step.
It works for any group scheme $J\to C$ over a $Y$-scheme $C$ with the
following data.

* `δ` acts on $C$ and `σ` acts on the total space of $J$, both by units
  on arbitrary $Y$-schemes.
* `GroupDilation J δ σ` says that the projection is equivariant and
  that for every $c\in C(W)$ and unit $r$ on $W$, the action induces a
  group homomorphism $J_c(W)\to J_{r c}(W)$. These are the first two
  conditions in `ActionStabilizer.IsSectionScaling` when the acting
  group is the multiplicative group.
* `E` and `T` represent the two scalar twists by the same line bundle
  $D$ on $Y$. For example, both can be formed with `scalarTwist`.

The base of the new group scheme is `T.bundle.left`. The underlying
scheme over it is `space`, with projection the twisted map from `E` to
`T`. To see how the group law descends, take a test $Z$ over this base.
For each $a:W\to Z$ over $Y$ and each frame $e$ of $D$ on $W$, read
the base coordinate $c(a,e)$ in that frame. The group `families` is the
subgroup of the product of the $J_{c(a,e)}(W)$ consisting of families
$j$ satisfying

$$
j(a \circ f,e')=\sigma\bigl(\operatorname{ratio}(f^*e,e'), f^*j(a,e)\bigr)
$$

for $f:W'\to W$, with $a \circ f: W'\to Z$.
Restriction followed by the change of frame is a group homomorphism,
which proves closure under the group operations.

`points` identifies maps over the twisted base with these families.
In the reverse direction the condition gives both naturality and change
of frame of a `TwistedPoint`, and its projection has the prescribed
base coordinates. Precomposition preserves the group operations by
reindexing. Thus `GrpObj.ofRepresentableBy` transports the law to the
scheme. `pointsMulEquiv` expresses the resulting group law and `coord`
is the homomorphism evaluating in any one of the frames. Its underlying
map is given by the total-space chart (`coord_left`).

Commutativity descends by testing on this product of groups, giving
`commGroup` for commutative $J$. The instances for smooth and affine
structure maps follow separately from `Dilation.Equivariant.map_property`.
The construction assumes the fibrewise group action and does not
establish its existence for a particular regular centralizer.
