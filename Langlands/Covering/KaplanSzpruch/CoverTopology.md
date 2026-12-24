# Compact open splittings of a finite cover

This proves the topological assertions of `LocalSplittingsStatement` from Kaplan–Szpruch §2, pp. 4364–4365, in the generality of a locally profinite base. The source and the precise hypotheses are given in `LocalSplittings.md`.

An open surjective continuous homomorphism is a quotient map. Discreteness of its finite kernel gives a covering map, and `Global.isProperMap_groupHom_of_finiteKernel` gives properness. A local homeomorphism pulls compact open neighborhoods back along a single local inverse. Together with Hausdorffness this proves local profiniteness upstairs. Composing a lift with the projection gives the subgroup inclusion, so the lift is an embedding, open if the subgroup is open.

Choose a sheet through the identity and intersect it with the preimage of the prescribed neighborhood. Van Dantzig's theorem gives a compact open subgroup in that intersection. The restriction of the projection is injective there, and inverting it on its image gives the desired homomorphism. Continuity follows from the open embedding of the sheet.
