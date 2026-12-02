# Lie-lattice containment from a generated congruence subgroup

Lean module `Langlands.GroupScheme.IntegralModel.CongruenceLieGeneration`.

Let `R` be a Henselian discrete valuation ring with fraction field `K`, and let `M` be a
smooth integral model of an affine `K`-group `G`. Write `𝔪` for the maximal ideal of `R`
and `L = M.lieLattice` for the image of its Lie module in the generic Lie algebra.

For any `R`-submodule `V` of the generic Lie algebra and any positive integer `n`,
`M.congruenceLieSubgroup hM V n` is a subgroup of `G(K)`. It consists of the elements of
`M(R)_n` whose classes under `M.congruenceLieHom` belong to the image of
`𝔪ⁿ V ∩ 𝔪ⁿ L` in `𝔪ⁿ L / 𝔪ⁿ⁺¹ L`. The definition pulls that additive subgroup back along
the congruence–Lie homomorphism, then maps the preimage into `G(K)`. The levels
`n` and `n + 1` satisfy `n < n + 1 ≤ 2n`.

- `Hom.map_congruenceSubgroupAt_le_congruenceLieSubgroup` applies to a homomorphism
  `N → M` of smooth models over `f : H → G` with `df(Lie(N)) ⊆ V`. Naturality of the
  congruence–Lie homomorphism identifies the class of the image of a point with the
  image of its class under the map on Lie quotients. The latter class lies in the
  image of `𝔪ⁿ V ∩ 𝔪ⁿ L` by `Hom.congruenceLieQuotientMap_mem`.
- `lieLattice_le_of_congruenceSubgroupAt_le` extracts from
  `M(R)_n ⊆ M.congruenceLieSubgroup hM V n` the hypothesis of
  `lieLattice_le_of_congruenceLieHom_mem`. Surjectivity of the congruence–Lie map and
  cancellation of a uniformizer power give `L ⊆ V + 𝔪 L`. Nakayama's lemma gives
  `L ⊆ V`.

Consequently one can establish `L ⊆ V` by verifying that generators of `M(R)_n`
come from the congruence subgroups of smooth models whose differential images lie in
`V`. This is the subgroup form of the congruence argument in the proof of the span
description of the Moy–Prasad Lie lattice in `KPMoyPrasadLieSpanProof`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Proposition A.5.19(3),
printed pp. 642–643, gives the congruence–Lie homomorphism and its surjectivity
over a Henselian base. The subgroup construction and containment are derived using
`CongruenceLieFunctorialityProof` and `CongruenceLieNakayama`.
