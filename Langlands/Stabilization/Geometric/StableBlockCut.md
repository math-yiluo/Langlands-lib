# Stable cuts around a semisimple block

The passage to the global Levi in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, requires evaluating distributions on products of orbital functions. This module gives a localization step for those evaluations using the support property of `DistributionBasis` on the Hecke space.

For a stable semisimple part $p$, `points p` denotes `ζ.locus V p` with the character and places inferred from $p$. This is the union of ordinary orbits lying over its semisimple classes. The first assertion of [`localization`](LocalizationProof.md) gives `block_zero`. Every form in the block $U(p)$ vanishes on a test whose support misses this union.

`Around p i U` requires a stable clopen set at place $i$ containing every projection of `points p`. At infinite places only the whole space is allowed. `Around.cut` multiplies the test by the pullback of this indicator. Closure of the Hecke space follows from `hecke_stableCutoffs`. By closedness of both sides, the removed part has support disjoint from `points p`, so every form in the block retains its value. A regular stable sum is multiplied by the indicator at any local representative. Indeed all points of all its ordinary orbits have the same indicator value by stable conjugacy modulo the central torus. The support axiom for the individual orbital forms then gives the assertion on each summand.

`cut_places` iterates the construction on any finite set of places. It tests membership in all the selected local sets simultaneously while preserving the entire block, including its nonorbital distributions.
