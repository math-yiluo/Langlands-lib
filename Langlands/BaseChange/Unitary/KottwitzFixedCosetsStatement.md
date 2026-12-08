# Fixed cosets under Frobenius powers

This module gives the setting for item U3 of the unitary base change argument. Let `A` be a group with automorphism `σ`, let `l` be a positive degree, and let `KL` be a subgroup. The `stable` field of `KottwitzLevel` expresses condition (a), namely `σ(KL) = KL`. The other two fields express surjectivity of `k ↦ k⁻¹ σ(k)` and `k ↦ k⁻¹ σ^l(k)` on `KL`, as in conditions (b) and (c). The subgroups `G` and `GE` are the fixed groups of `σ` and `σ^l`. The levels `K` and `KE` in these fixed groups are the respective intersections with `KL`.

`KottwitzFixedCosetsStatement` identifies the two fixed-point sets on the coset set `A / KL` with the images of `G / K` and `GE / KE`. The maps take each represented coset to the ambient coset of the same representative and are injective by the coset equality criterion.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), 237–250, §1, printed p. 240, conditions (a)–(c) and the identification of the fixed cosets. Literature ID `kottwitz-1986-base-change-unit-elements`, SHA-256 `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`. [Numdam](https://www.numdam.org/item/CM_1986__60_2_237_0/)
