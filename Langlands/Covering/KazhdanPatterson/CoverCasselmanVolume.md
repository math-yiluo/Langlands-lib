# Double coset indices of central fundamental elements

Module `Langlands.Covering.KazhdanPatterson.CoverCasselmanVolume`.

In the setting of `CoverPrincipalLevel` and `CoverCartanLattice`, the module bounds the number of single cosets of a good lifted level in the double coset of a central fundamental element. The bound is the inverse Haar modulus of conjugation by that element on the lifted radical of its maximal parabolic. This is the volume input of the square-integrability estimate.

## Declarations

- `IsKPGoodLevel.hasIwahoriIntersectionDecomposition`: for a good level `a` and every root set `J`, the multiplication map from the product of the intersections of `kpLevelSubgroup σ D a` with the lifted opposite radical, the covered Levi `kpStandardLevi σ J` and the lifted radical `kpStandardUnipotent σ D hn J` to the lifted level is bijective (`HasIwahoriIntersectionDecomposition`).
- `kpFundamentalCentral_mem_normalizer`: the central fundamental element of `a` normalizes the lifted radical of `a`.
- `IsKPGoodLevel.doubleCosetIndex_kpFundamentalCentral`: for a good level `b` and a simple root `a`, the double coset index `doubleCosetIndex (kpLevelSubgroup σ D b) z_a` of the central fundamental element `z_a = kpFundamentalCentral σ ϖ a` is nonzero and at most the inverse of `HaarModulus.closedNormalizerCharacter` of the lifted radical of `a` at `z_a`.

## Proofs

Surjectivity of the factorization map is `IsKPGoodLevel.factor`. For injectivity, project two factorizations to `GL_{s+1}(F)`. The projected factors lie in the principal congruence subgroup and in the opposite radical, the Levi subgroup and the radical of the block shape of `J`. The block Iwahori product is injective (`BlockShape.iwahoriProduct_injective`), so the projected factors agree. The projection is injective on the lifted level, because the lifted level is the image of the principal level under the open splitting.

For the index, conjugation by `z_a` maps the intersection of the good level with the lifted radical into itself, and conjugation by `z_a⁻¹` does the same for the lifted opposite radical (`IsKPGoodLevel.conj_mem_inf_unipotent`, `IsKPGoodLevel.inv_conj_mem_inf_opposite`). The element `z_a` commutes with the covered Levi, so conjugation fixes the Levi intersection. `doubleCosetIndex_le_unipotent_contraction` bounds the double coset index by the relative index of the conjugated radical intersection. `contractedIntersection_relIndex` identifies that relative index with the inverse Haar modulus.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), VII.1.2, printed pp. 221–224, reduces square integrability to estimates of matrix coefficients on the double cosets `K a K` of the Cartan decomposition and of their volumes. The index bound through the contracted radical is the corresponding computation for compact open subgroups with Iwahori decomposition, Theorem V.5.2, printed p. 123, carried to the cover as in Kaplan and Szpruch, *A note on the representation theory of central extensions of reductive p-adic groups*, §2, printed p. 4365.
