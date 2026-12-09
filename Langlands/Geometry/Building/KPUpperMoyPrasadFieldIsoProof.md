# Proof of the upper Moy–Prasad comparison under coefficient isomorphisms

`upperMoyPrasadFieldIso` proves `UpperMoyPrasadFieldIsoStatement`. It identifies the upper reduced buildings and matches the minimal congruent Moy–Prasad subgroups and Lie lattices at corresponding apartment points at every nonnegative real depth. These are the groups and lattices entering the unramified comparison of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1(1).

The proof uses `exists_chartIso_of_fieldIso_with_depth`. It first conjugates the source maximal split torus onto the target one. With the tori aligned, it compares the root subgroups using field restriction and transport of the target apartment. It compares the centralizer filtration using transport of the minimal congruent torus subgroups. The two comparisons identify the full depth subgroup, and conjugation covariance gives the equality for the original point map.

At each depth, `map_baseChangeMap_mem_moyPrasadDepthLie_iff` uses that equality of integral point subgroups and the isomorphism of integer rings induced by the valuation comparison. Smooth extension yields maps of the two models over the target ring. Their differentials carry the Lie lattices into each other, and Lie lattice descent reflects membership to the source ring.
