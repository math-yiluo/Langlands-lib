# Transport of the central shift along an isomorphism of Levi groups

`Langlands.Endoscopy.Weighted.diagramShiftTransport` proves
[`DiagramShiftTransportStatement`](DiagramShiftTransport.md). The proof
constructs one shift for the transported pinning and uses its cocharacter
map in the torus comparison. It needs an isomorphism $q$ of the Levi groups
over $F$ and makes no choice of an extension to the ambient groups.

## The transported shift

Write $f$ for the original covering map and $i_N$ for the embedding of
its target in the ambient group in `IsAmbientLeviCover`. The new maps are
$q\circ f$ and $i_N\circ q^{-1}$. Their composite is unchanged. The latter
map is still a monomorphism and has exactly the same image on every test
scheme by `SubgroupFunctor.range_iso_comp`. This preserves both the
centralizer it represents and the preimage condition on the cover.

The pinning in `DiagramPinned.moved` keeps the torus and composes its
inclusion with $q$. Functoriality of base change therefore gives the new
cocharacter square by postcomposing the old one with $q_K$. The torus
isomorphism of `GaloisPinningData.transportIso` is the identity, so its
base change acts trivially on cocharacters. The root indices are unchanged.
The root evaluation formula for a root datum equivalence gives `moved_root`,
and the support comparison and the formula for transported coroots give
`moved_based`.

Applying `rootDatumEquiv_comp_starAction` to cocharacters shows that the
star actions agree on this common lattice. The ordinary Galois action on
cocharacters also stays the same, since the torus over $F$ stays the same.
Faithfulness of the cocharacter action of root datum automorphisms then
preserves `RationalChamber`. The map `movedCenter` takes the old central
cocharacters as values in the intersection of the transported root kernels.
Equality of the star actions gives its equivariance. These data define
`movedShift` with precisely the original `inner` map.

## Central Lie vectors

For a tensor $w$ in the barred centre, `moved_vector` compares the two
central coordinates character by character. On a pure tensor this follows
from the common character–cocharacter pairing of the split torus and the
unchanged underlying central cocharacter. Additivity extends the equality
to all tensors.

The witness for membership in `stableToralClass` consists of a torus tangent
vector and a geometric conjugating point. Keep the tangent vector. Its image
under the new inclusion is the differential of $q$ applied to its old image,
by composition of `Lie.targetMap` and `Lie.kernelBaseChangeEquiv_target`.
The differential commutes with extending coefficients and intertwines the
adjoint actions. Thus the conjugating point maps forward by $q$. Every
geometric point of the new group lifts along $q$ by its inverse, and
`Lie.targetEquiv` makes the differential injective. The same identities
therefore give the converse and identify the conditions of fixedness under
all geometric points. Keeping $w$ proves both directions of `Transports`.
Finally, the differential of $q\circ f$ is the composite of the differentials.
Linearity gives the asserted equality of shifts for every $Z$ and $X$.

## The corrected torus comparison

Let $N$ be the image of $u$ on $K$-points. Suppose $v\circ q=c\circ u$
and $c$ acts on those ambient points by conjugation by $yd$ with $d\in N$.
For a map $j$ from the split torus to $M_K$, `on_split_torus` proves

$$c_K\circ j=\operatorname{Int}(yd)\circ j.$$

Indeed `baseChangeCoeffEquiv_map` identifies the point action of $c_K$
with that of $c$, and `rationalPoints_map_innerIso` computes conjugation.
The two composites thus agree on $K$-points. `IsSplitTorus.hom_ext_kpoints`
applies because $K$ is infinite and $M_K$ is affine. This step uses no
finite type assumption on $M$.

Use the original torus isomorphism and write $a\in N$ for its correction
at the identity. Postcomposing the original square by $c_K$ and applying
the comparison to $j=\operatorname{Int}(a)\circ i$ gives
$\operatorname{Int}(yd)\circ\operatorname{Int}(a)\circ i
=\operatorname{Int}(y(da))\circ i$. Hence $da\in N$ is the new correction.
Surjectivity of $q$ on $K$-points gives the image of $v$ as
$(yd)N(yd)^{-1}$. Since $d$ normalizes $N$, this is $yNy^{-1}$.
