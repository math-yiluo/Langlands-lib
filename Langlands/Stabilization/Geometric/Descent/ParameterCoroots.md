# Coroots of the original centralizer and the endoscopic intersection

Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 32–34, compares the dual centralizers using coroots on the common torus. `modelCoroots` records the coroots by the dual root condition of the matrix model. By `IsDualEmbedding` this is the coroot range of a root datum for the original geometric torus inclusion.

For a closed subgroup sharing a split torus with an ambient group, `roots_subset_comp` gives containment of roots. The Weyl image of the ambient closed split torus is finite, so `IsRootDatumOf.sameTorusSubgroupEmbedding` supplies a map of indices preserving both roots and coroots. Its coroot identity gives containment of the two coroot ranges.

`EllipticPresentation.modelCoroots_le` applies this argument over the algebraic closure to the common maximal torus in a represented connected reductive full centralizer and its separated ambient group. Closedness follows by base change, the two torus inclusions compose by the factorization of the original torus, and the two dual models supply the root data. Substitution in `TorusMatch.coroots_inter` gives `TorusMatch.intersection` for realized parameters differing by a translate from the dual centre of the centralizer. The coroot inclusion is thus proved independently of any comparison between the two endoscopic groups.
