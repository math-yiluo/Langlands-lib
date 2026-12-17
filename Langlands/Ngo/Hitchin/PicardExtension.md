# Extension of structure group on Picard components

Let $X$ be a scheme over a field $k$ and $i:J\to K$ a homomorphism of
commutative group schemes over $X$. Suppose both groups are affine,
flat and locally of finite presentation over $X$. Then
`picardComponentsMap X i` is the additive map from `picardComponents X J`
to `picardComponents X K` induced by extension of structure group.
The motivating case is $J_a^0\to J_a$ in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 4.10.2, pp. 71–72.

An equivariant map $P\to Q$ of torsors along $i$ exhibits $Q$ as an
extension of $P$. `picardComponentsMap_class` sends the class of $P$ to
the class of any such $Q$. The construction chooses an extension via
`FppfTorsor.Along.exists_extension`. The comparison of two extensions
along an isomorphism of source torsors identifies the resulting classes.

To handle the other generators of the component relation, extend the
whole family on $S\times_k X$. The group hypotheses needed for extension
are stable under base change. At a rational parameter, `picardFiberAlong`
pulls back the equivariant map, then uses naturality of the comparisons
for composite and identity pullbacks of group schemes. This identifies
the two specialized extensions with representatives in a common connected
family.

The map preserves zero by the map of trivial torsors. For additivity,
`Along.exists_product` induces a map on the contracted products, so the
formula on representatives applies to sums. Applying that formula to
identity and composite equivariant maps proves functoriality.

`picardComponentsMap_surjective` deduces surjectivity if every $K$-torsor
admits a reduction along $i$. `anisotropic_iff_of_picardComponentsMap`
uses the finite kernel and range criterion for group homomorphisms.
If the component map is surjective with finite kernel, then
`Anisotropic X J` is equivalent to `Anisotropic X K`. These results
leave the geometric hypotheses on reductions and kernels in Lemma
4.10.2 to be verified for the inclusion of the relative identity component.
