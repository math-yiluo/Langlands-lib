# Almost compact products on Levi components

Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–40, uses a sum of products with one distinguished finite place in (3.10)–(3.12′). The following spaces and estimates describe regularity and support of function representatives for this construction.

For a global Levi group \(M\), central torus \(W\), character \(\zeta\) and finite set \(V\), `componentCentral` imposes transformation by \(\zeta_V^{-1}\). On the full product of local groups of a component, `almostCompactComponent` requires this transformation, smoothness and finite archimedean type for the chosen compact, a single finite level, and the following condition for every compact subset \(A\) of the real height space. There is a compact set \(C\) of points of the component such that
\[
 \operatorname{tsupp}(f)\cap H_M^{-1}(A)
 \ \subset\ (\operatorname{im} W_V\cap\ker H_M)\, C.
\]
`almostCompact` imposes these conditions on each global component by taking the intersection of the inverse images under component restrictions. The finite level on a component works over the whole height space.

`level_of_scalar_translates` gives the finite level of a locally constant function compactly supported modulo a central subgroup acting by scalar translations. Compactness of a set of support representatives makes local constancy uniform for pairs of translates near the identity. Van Dantzig's theorem gives a compact open subgroup whose square lies in that neighbourhood of pairs. Centrality and the scalar law extend the equality to the nonzero locus. Applying it to the inverse pair proves equality also at zeros. This argument allows a nonunitary character.

In `almostCompact_products`, the distinguished spaces at the splitting coordinates satisfy `SupportBoundsAt`, `FactorCentral` and membership in the local almost compact height space. An `OrdinaryFactor` at any other place has compact support modulo the local central image and is the component restriction of a `HeckeFactor`. With the common centre identification and all infinite places present, the theorem proves both `SupportedProducts` and membership in `almostCompactComponent` for the entire single-place span. It applies the product character law, `ArchCompact.regular_prod` and `product_finiteSmooth` on generators. The distinguished factor is locally constant with a fixed level. The ordinary factors use `OrdinaryFactor.level`. The height bound follows from `SupportedProducts.heightKernelSupport`.

`almostCompact_restrict` takes a function in `almostCompact` with the componentwise `SupportedProducts` property and proves membership of its restriction in the geometric Hecke space on the central height domain. Surjectivity on component indices supplies the central law and regularity on every tuple of local components. The compact support estimate there uses the projected height bound of the products. These results concern representatives satisfying the local hypotheses. They do not assert the existence of the local epsilon maps or identify their orbital values.
