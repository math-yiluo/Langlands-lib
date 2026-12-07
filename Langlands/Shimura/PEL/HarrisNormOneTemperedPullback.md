# Pullback of a Hilbert action from the norm-one group

`finitePart_toSubmodule_comp_normOneProjection` identifies the two finite-vector submodules directly from their coincident orbit spans. This equality is available for the Hilbert action before specifying its differentiated action.

The second projection in `splitCentreEquiv` is the group homomorphism `normOneProjection`. It is the identity on the norm-one factor and sends the positive real scalars to the identity. Its surjectivity carries irreducibility to the pullback. A central character on the norm-one group composes with the induced centre projection to give a character on the full real centre.

The compact stabilizer `normOneCompactStabilizer` is \(K_\infty\cap G_1\) viewed inside \(G_1\). The normalization preserves \(K_\infty\) by `normalized_mem_archimedeanCentralizer` and retracts it onto this compact factor. Consequently, the full stabilizer and the compact factor have the same orbits for the pulled-back action. Their orbit spans give the same finite vectors. Restricting any continuous finite-dimensional \(K_\infty\)-type to the compact factor embeds its intertwiner space into the corresponding compact intertwiner space, proving admissibility of the pullback.
