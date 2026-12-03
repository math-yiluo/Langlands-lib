# Lifted principal congruence subgroups of a local cover

Module `Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel`.

Let `σ` be a central two-cocycle on `GL_{s+1}(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field `F` with `(n : F) ≠ 0`, and let `D : LocalSplitData (projection σ)` be an open splitting of the extension over an open subgroup `D.base`, which gives the extension its topology `D.topology`. The module lifts the principal congruence subgroups of `GL_{s+1}(F)` through `D` and proves that small lifts have Iwahori factorizations relative to the canonical lifts of all standard unipotent radicals and their opposites.

## Declarations

- `LocalSplitData.eventually_lift_eq_of_powerMapOpenAtOne`: let `s : H →* E` lift a continuous homomorphism `j : H →* G` through `π`, where the `e`-th power map of `H` preserves the identity neighbourhood filter and the central kernel of `π` is killed by `e`. Near the identity of `H`, `j` lands in `D.base` and `D.lift ∘ j` agrees with `s`.
- `kpBlockSplitting σ hn J` and `kpOppositeBlockSplitting σ hn J`: the unique homomorphic lifts of the standard unipotent radical of the shape `kpRootShape (s + 1) J` and of its opposite radical (`blockUnipotentSplitting`, `oppositeBlockUnipotentSplitting`). `projection_kpBlockSplitting` and `projection_kpOppositeBlockSplitting` say that they lift the inclusions. `mem_kpStandardUnipotent_iff_exists_blockSplitting` identifies `kpStandardUnipotent σ D hn J` with the range of `kpBlockSplitting σ hn J`.
- `kpLevelSubgroup σ D a`: the image under `D.lift` of the part of the principal congruence subgroup `Conductor.principalLevelSubgroup F s a` (the matrices congruent to the identity modulo the `a`-th power of the maximal ideal) that lies in `D.base`. `mem_kpLevelSubgroup` unfolds membership, `isOpen_kpLevelSubgroup` and `isCompact_kpLevelSubgroup` give openness and compactness in `D.topology`, and `kpLevelOpenSubgroup` bundles it as an open subgroup. `projection_mem_of_mem_kpLevelSubgroup` says that its elements project into the principal level.
- `IsKPGoodLevel σ D hn a`: the level `a` is positive, its principal congruence subgroup lies in `D.base`, and for every root set `J` the splitting `D.lift` agrees on the level with `kpBlockSplitting σ hn J` on the standard radical and with `kpOppositeBlockSplitting σ hn J` on the opposite radical. `IsKPGoodLevel.mono` passes this to larger levels.
- `exists_isKPGoodLevel`: every identity neighbourhood of `GL_{s+1}(F)` contains the principal congruence subgroup of a good level. `exists_isKPGoodLevel_subset`: every identity neighbourhood of the cover contains the lifted subgroup of a good level.
- `IsKPGoodLevel.factor`: for a good level `a` and every root set `J`, every element of `kpLevelSubgroup σ D a` is a product `l * m * u` of elements of the lifted level lying in the range of `kpOppositeBlockSplitting σ hn J`, in the covered standard Levi `kpStandardLevi σ J`, and in `kpStandardUnipotent σ D hn J`.
- `IsKPGoodLevel.mem_inf_unipotent_iff` and `IsKPGoodLevel.mem_inf_opposite_iff`: for a good level, the intersections of the lifted level with the lifted radical and with the lifted opposite radical consist exactly of the canonical lifts of radical elements of the principal congruence subgroup.

## Proofs

The germ statement pulls `D.base` back to an open subgroup of `H`. On it, both `s` and `D.lift ∘ j` lift `j`. Their `e`-th powers agree because the kernel of `π` is central and killed by `e`, so they agree on all `e`-th powers. These fill a neighbourhood of the identity by the power-map hypothesis (`eventually_eq_lifts_of_powerMapOpenAtOne`). The power maps of the standard and opposite block radicals are homeomorphisms because `n` is invertible in `F` (`powerMapOpenAtOne_blockUnipotent`, `powerMapOpenAtOne_oppositeBlockUnipotent`).

There are finitely many root sets, so the agreement neighbourhoods of all standard and opposite radicals intersect in an identity neighbourhood of `GL_{s+1}(F)`. Intersecting further with `D.base` and with a given neighbourhood, `Conductor.exists_pos_principalLevelOpenSubgroup_subset` gives a positive principal level inside it. Such a level is good.

For the factorization, the positive principal congruence subgroup has the block Iwahori factorization for every block shape (`principalLevelSubgroup_iwahoriProduct_bijective`). Since `D.lift` is a homomorphism on `D.base`, it carries the factorization `k = l m u` to the cover. The good-level agreement identifies the lifts of `l` and `u` with the canonical lifts, and the lift of `m` projects into the Levi subgroup. The description of the intersections uses that an element of the lifted level determines the level element it lifts through its projection.

The lifted level is the image of an open subset of `D.base` under the open embedding `D.lift`, hence open. It is also the image of the compact set of level elements, which is compact in the closed subgroup `D.base`, hence compact.

## Sources

Kaplan and Szpruch, *A note on the representation theory of central extensions of reductive p-adic groups*, §2, printed p. 4365, fix a basis of compact open subgroups with Iwahori factorizations and a lifting of a small one. Their Lemma 2.2 says that for small members of the basis this lifting agrees with the canonical splittings of the unipotent radicals of standard parabolics and their opposites. Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 43, give the local splitting of the cover of `GL_r`.
