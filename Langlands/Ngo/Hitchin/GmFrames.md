# Frames on a spectral curve

For $G=\mathrm{GL}(r)$, Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.4.1 (p. 59) and §5.1 (pp. 90–91), describes the symmetry groupoid as
invertible modules on the spectral curve $Y_a$ and uses pullback to its
normalization. The comparison below isolates the passage from multiplicative
torsors on the curve to invertible modules. It makes sense for arbitrary
schemes, including the parameterized schemes used in families. Identifying
regular centralizer torsors with multiplicative torsors on a spectral cover
is a separate step.

`GmFrameStatement` asserts the existence of `GmFrameEquivalence`. For every
scheme $Y$ this gives an equivalence from the groupoid of line bundles to the
groupoid of fppf $\mathbb G_m$-torsors. Its forward functor sends $L$ to the
torsor whose points over $t:T\to Y$ are isomorphisms
$t^*\mathcal O_Y\simeq t^*L$. The point bijection respects restriction via
the presheaf of isomorphisms. The left action of a unit precomposes the
frame with multiplication by that unit, and an isomorphism of lines acts by
postcomposition with its pullback.

For each map $f:Z\to Y$, `pullIso` compares the forward functors by a natural
isomorphism after pullback. `GmTorsor.pull` uses `Gm.baseChangeIso` to change
the acting group on $Z$. No compatibility of these isomorphisms for composites
is imposed. The `product` field requires the inverse functor on classes to
take every contracted product to addition in the Picard group.

Given such data, `toClass_eq_iff` follows by full faithfulness of the inverse
functor and the classification of lines up to isomorphism. The unit gives
`toClass_frame`, hence surjectivity by taking a representative of each Picard
class. For `toClass_pull`, apply `pullIso` to the inverse image of the torsor
under the equivalence and use the counit to identify the resulting torsor
with its pullback. Taking classes yields ordinary Picard pullback.
