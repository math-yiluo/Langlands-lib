# Contracting central elements of covered standard Levis

Module `Langlands.Covering.KazhdanPatterson.CoverIwahoriContraction`.

The setting is that of `CoverPrincipalLevel`: a central cover of `GL_{s+1}(F)` by the `n`-th roots of unity with an open local splitting `D`, `(n : F) ≠ 0`, the canonical splittings `kpBlockSplitting σ hn J` and `kpOppositeBlockSplitting σ hn J` of the standard and opposite radicals of the shape `kpRootShape (s + 1) J`, and the lifted principal congruence subgroups `kpLevelSubgroup σ D a`. Conjugation by an element over a block scalar matrix whose uniformizer exponents weakly decrease along the blocks preserves the intersections of good lifted levels with the lifted radical, and conjugation by its inverse preserves their intersections with the lifted opposite radical. The module shows that an element of the covered standard Levi which commutes with that Levi and lies over a block scalar matrix whose uniformizer exponents strictly decrease along the blocks is an Iwahori contraction of the good lifted levels in the sense of `Jacquet.IsIwahoriContraction`. These are the hypotheses of the generic coefficient estimates for normalized Jacquet exponents.

## Declarations

- `radicalConj J d hd` and `oppositeRadicalConj J d hd`: conjugation by an element `d` of the Levi subgroup of `kpRootShape (s + 1) J` as an endomorphism of its standard or opposite radical.
- `kpBlockSplitting_conj` and `kpOppositeBlockSplitting_conj`: for `z` in the cover whose projection lies in that Levi subgroup, `z * s u * z⁻¹ = s (d u d⁻¹)` with `d` the projection of `z`, for both canonical splittings `s`.
- For a uniformizing element `ϖ`, natural numbers `k i` attached to the blocks of `kpRootShape (s + 1) J`, and `g` in the cover projecting to the block scalar matrix with entries `ϖ ^ k i`:
  - `IsKPGoodLevel.conj_mem_inf_unipotent` (for `k` weakly decreasing): conjugation by `g` maps the intersection of a good lifted level with the lifted radical into itself;
  - `IsKPGoodLevel.inv_conj_mem_inf_opposite` (for `k` weakly decreasing): conjugation by `g⁻¹` maps its intersection with the lifted opposite radical into itself;
  - the remaining items assume `k` strictly decreasing:
  - `IsKPGoodLevel.exists_pow_conj_mem`: every element of the lifted radical is carried into the good lifted level by some positive power of `g`;
  - `IsKPGoodLevel.exists_pow_inv_conj_mem`: for every open subgroup `L` of the cover, one power of `g⁻¹` carries the whole intersection of the good lifted level with the lifted opposite radical into `L`.
- `mem_kpStandardLevi_and_pow_mem_center`: a lift `w` of a block scalar matrix lies in the covered Levi `kpStandardLevi σ J`, and `w ^ n` is central there.
- `IsKPGoodLevel.isIwahoriContraction`: if moreover `g` lies in `kpStandardLevi σ J` and commutes with it, then `g` is an Iwahori contraction of the good lifted level, relative to the lifted radical `kpStandardUnipotent σ D hn J`, the covered Levi and the lifted opposite radical.
- `hasIwahoriContractionBasisAt_kpStandard`: such a `g` has Iwahori contraction data on good lifted levels whose intersections with the covered Levi lie in any prescribed open subgroup of it (`Jacquet.HasIwahoriContractionBasisAt`).

## Proofs

The equivariance follows from uniqueness of the canonical splittings. Conjugating `s` by `z⁻¹` after transporting its argument by `d` gives another homomorphic lift of the radical, which must equal `s`.

For the level statements, an element of the intersection of a good lifted level with the lifted radical is the canonical lift of a radical element of the principal congruence subgroup (`IsKPGoodLevel.mem_inf_unipotent_iff`, `IsKPGoodLevel.mem_inf_opposite_iff`). By equivariance, conjugating it by `g` or `g⁻¹` amounts to conjugating the radical element by the block scalar or its inverse. The forward ratios `ϖ ^ (k i - k j)` are integral, so the principal level is preserved (`GeneralLinear.principal_upper_conj`, `GeneralLinear.principal_lower_inv_conj`). For an arbitrary element of the lifted radical, powers of the block scalar conjugate the radical element to the identity (`BlockShape.tendsto_blockScalar_pow_conj`). The principal level is an open neighbourhood of the identity, so some power lands in it. For the uniform contraction, choose a good level `a'` whose lift lies in `L` (`exists_isKPGoodLevel_subset`). The forward ratios of the `a'`-th power lie in the `a'`-th power of the maximal ideal. The inverse conjugation therefore moves the principal level `a` into level `a' + a`, which lies in level `a'` (`BlockShape.blockScalar_inv_conj_mem_principalLevel`). The good-level agreement then puts the canonical lift into the lifted level `a'`.

A lift of a block scalar matrix projects into the center of the product of the block groups, since block scalars commute with every block diagonal matrix. Its commutators with the covered Levi lie in the central kernel, which is killed by `n`, so its `n`-th power is central (`pow_mem_center_of_coveredLeviBlockProjection_mem_center`). Centrality of `g` makes the Levi condition of an Iwahori contraction immediate. The factorization is `IsKPGoodLevel.factor`. Openness of the given subgroup of the covered Levi provides an open set of the cover with the same trace, and a good lifted level inside it gives the small Levi intersections.

## Sources

Kaplan and Szpruch, *A note on the representation theory of central extensions of reductive p-adic groups*, §2, printed p. 4365, note that the unipotent radical of a parabolic has a unique lifting to the cover, equivariant for the parabolic, and that the powers of an abelian subgroup to the order of the central kernel are central in its preimage. Their Lemma 2.2 on the same page transports the Iwahori decomposition of small compact open subgroups to the cover. Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem V.5.2, printed p. 123, gives the corresponding contraction properties for the linear group.
