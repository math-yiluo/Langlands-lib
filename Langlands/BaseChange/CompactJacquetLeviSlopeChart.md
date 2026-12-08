# Product Weyl coordinates in a regular Levi slope chamber

For a nonarchimedean local field \(F\) with its valuation-induced topology,
`compactJacquetRegularLeviChamber B` consists of the elements in the ordered
slope chamber of a block Levi that are regular semisimple in the ambient
general linear group. For each `CompactJacquetSlopeTorus F B`, the corresponding
`leviOrbitRange` consists of the chamber elements whose ambient images lie in
that torus's chamber orbit range.

`compactJacquetLeviSlopeChart` proves that representatives of Levi conjugacy
classes of these tori give pairwise disjoint open regions that cover the
regular Levi chamber. For each torus \(T\) one can choose an element \(a\) of
this chamber with ambient centralizer \(T\). The centralizers of the blocks of
any such \(a\) define the tori for a product Weyl map. Its image intersects
the regular Levi chamber in the region of \(T\), and the inverse image of
that region consists of all quotient coordinates paired with torus tuples
in the regular Levi chamber.

Coverage and disjointness follow by pulling back the ambient torus partition.
Openness follows from openness of each ambient orbit range and continuity of
the Levi embedding. To identify the image, lift an ambient Weyl quotient
coordinate for a point in the region. `compactJacquetSlopeConjugacy` places
the lifted conjugator in the Levi. The torus membership criterion
`WeylTorus.leviEmbedding_mem_iff` and block regularity supply the block
torus coordinates. Conversely, the product Weyl map conjugates its torus tuple
by an element of the Levi, so the tuple and the image satisfy the same chamber
and ambient regularity conditions. The embedded tuple belongs to \(T\) by
the same torus membership criterion.

This is a product-torus refinement of the regular chamber decomposition used
in the proof of Proposition 2.1 of Laurent Clozel, *The fundamental lemma for
stable base change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 259–262
(`clozel-1990-fundamental-lemma-stable-base-change`, SHA-256
`05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`).
