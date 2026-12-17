# The Borel of the connected dual centralizer

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.8, p. 17, equips the connected centralizer $\widehat H$ with the maximal torus and Borel induced by the pinning of $\widehat G$. For the pinned complex dual group `Langlands.Ngo.dualBorelHom` is the inclusion of the dynamic parabolic of a cocharacter positive on the chosen simple roots. `dualBorelPair` proves that it is a Borel subgroup containing the given maximal torus.

For a split pinning, the chosen cocharacter is regular and has centralizer equal to the torus. The regular cocharacter criterion makes the represented parabolic a Borel subgroup. The map from the centralizer into the parabolic supplies the factorization of the torus inclusion.

In the complex dual group the character attached to a coroot of the original datum has positive pairing precisely for a positive root of the flipped base (`dualPositive_iff`). This follows by transporting positivity through the Chevalley root datum equivalence. Each root of the endoscopic dual is one of these characters, so the ambient cocharacter stays regular on the subsystem. By `IsKappaBase` it gives the same signs there as the cocharacter of the endoscopic pinning. The regular cocharacter criterion thus identifies their dynamic parabolics on $\widehat H$ (`dualBorel_restrict`).

`dualBorel_comap` applies to any `IsDualNeutralEmbedding` with the specified common torus. It is a closed embedding because it factors as an isomorphism followed by the inclusions of the identity component and of the full centralizer. The inverse image formula for dynamic parabolics under closed embeddings identifies the Borel of $\widehat H$ with the inverse image of the Borel of $\widehat G$ as subgroup functors.
