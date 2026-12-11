# The Kottwitz level of the field case as a topological level

Notation as in `Langlands.BaseChange.Unitary.SimilitudeFieldLevel`: \(F\) a nonarchimedean local
field of characteristic zero, \(\breve{\mathcal O}\) = `Integers F` (assumed a discrete valuation
domain), \(\breve F\) its fraction field with the topology `frobeniusCompletionTopology F`, \(D\)
an `UnramifiedSimilitudeDatum F n` of degree \(d\) with base similitudes \(G_F\) (`D.base.G`),
extended similitudes \(G_L\) (`D.upper.G`), generator action \(\theta\) and norm `D.norm`, and
\(P\) a `FieldCompletedCoordinates D` with completed coordinates \(\Psi\) = `P.groupMap` into
\(A=\bigl(\mathrm{GL}_n(\breve F)\times\breve F^\times\bigr)^{k+1}\). The Kottwitz level
`P.level` has Frobenius \(\sigma_A\), degree \(d\), and level \(K_L\) the integral points; its twist
`P.twist` has exponent \(j'\) with \(jj'\equiv1\pmod d\).

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1, printed pp. 240–244 (`kottwitz-1986-base-change-unit-elements`), compares orbital integrals
on \(G=A^{\sigma}\) and \(G_E=A^{\sigma^l}\) for the levels \(K=G\cap K_L\) and \(K_E=G_E\cap K_L\).
The Library's form of that comparison, `kottwitzUnitOrbitalIntegral_eq`, asks that \(A\) be a
Hausdorff topological group, \(\sigma\) continuous, \(K_E\) compact and open in \(G_E\), and \(G_E\)
locally compact and second countable. This file proves these for `P.level` and identifies
\((G, K)\) with \((G_F, K_F)\) and \((G_E, K_E, \sigma^{j'}, \text{norm})\) with
\((G_L, K_L^{\mathrm{hs}}, \theta, \)`D.norm`\()\) as topological groups, where \(K_F\) and
\(K_L^{\mathrm{hs}}\) are the hyperspecial levels `D.base.K` and `D.upper.K` (the similitudes
whose matrix lies in the units of the matrix order). These identifications are what the
unramified unitary group case does in `Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison`.

The topological statements are made with the local instances `frobeniusCompletionTopology F`,
`frobeniusCompletionValuativeRel F` and `frobeniusCompletion_isValuativeTopology F` on \(\breve F\),
as in `Langlands.BaseChange.Unitary.FrobeniusCompletionMatrix`.

## Statements

Generic:

- `subgroupEquivOfIsEmbedding f hf S hS`: a group homomorphism \(f:H\to A\) that is a topological
  embedding with image the subgroup \(S\) gives a topological group isomorphism \(H\cong S\);
  `subgroupEquivOfIsEmbedding_val`: its value is \(f\).
- `continuous_cyclicShiftAut σ₀ h k`: the shifted automorphism is continuous if \(\sigma_0\) is.
- `continuous_revTranspose`: the antidiagonal transpose is continuous.
- `hasCompactPowers_map_iff f hf x`: for a monoid homomorphism \(f\) that is a closed embedding,
  \(f(x)\) has compact powers (`HasCompactPowers`, powers in a compact set) iff \(x\) does.
- `units_mem_range_map_of f hf u h₁ h₂`: for an injective ring map \(f:R\to K\), a unit \(u\) of
  \(K\) with \(u,u^{-1}\in f(R)\) is the image of a unit of \(R\).

Completed points:

- `mem_range_cyclicSimilitudeIntegralMap_iff F n k x`: \(x\) is an integral point of the cyclic
  product iff each coordinate is an integral point.
- `mem_range_similitudeIntegralMap_iff F n x` (for \(n\ne0\)): a point \(x=(G,N)\) of
  \(\mathrm{GL}_n(\breve F)\times\breve F^\times\) is in
  \(\mathrm{GL}_n(\breve{\mathcal O})\times\breve{\mathcal O}^\times\) iff all entries of its
  similitude pair \((G, N\,(G^{-1})^\tau)\) and of that of \(x^{-1}\), namely
  \((G^{-1}, N^{-1}G^\tau)\), lie in \(\breve{\mathcal O}\).
- `completedSimilitudeAmbient_isTopologicalGroup`, `completedSimilitudeAmbient_t2Space`:
  \(\mathrm{GL}_n(\breve F)\times\breve F^\times\) is a Hausdorff topological group.
- `continuous_completedSimilitudeFrobenius F n J`, `continuous_antidiagonalSimilitudeFrobenius`:
  the Frobenius of the unitary similitude group of a Hermitian form is continuous.
- `continuous_similitudePair`: the similitude pair is continuous.

For the datum \(D\):

- `ambientExtend_mem_KH_iff y`: scalar extension of matrix units preserves and reflects
  membership in the units of the matrix order.
- `baseChange_mem_upper_K_iff g`: \(g\in K_F\) iff its base change lies in
  \(K_L^{\mathrm{hs}}\) (no splitting hypothesis; compare `baseChange_mem_K_iff`, which assumes
  split coefficients).
- `secondCountableTopology_upper_G`: \(G_L\) is second countable.

In the namespace `UnramifiedSimilitudeDatum.FieldCompletedCoordinates`:

- `mem_order_iff Y`: a matrix of the extended matrix algebra has integral entries iff all
  completed coordinates of its entries and of their conjugates are integral.
- `matrixUnit_mem_KH_iff g`: the matrix of \(g\in G_L\) is a unit of the matrix order iff the
  similitude pairs of all coordinates of \(\Psi(g)\) and of \(\Psi(g)^{-1}\) are integral.
- `groupMap_mem_KL_iff g`: \(\Psi(g)\in K_L\) iff \(g\in K_L^{\mathrm{hs}}\).
- `continuous_matrixCoord r`, `continuous_groupMap`: continuity of the coordinates.
- `isEmbedding_matrixPair`: \(Y\mapsto(\text{matrixPair}_r(Y))_r\) is a topological embedding of
  the extended matrix algebra.
- `isEmbedding_groupMap`: \(\Psi\) is a topological embedding.
- `continuous_level_σ`: \(\sigma_A\) is continuous.
- `upperEquiv : D.upper.G ≃ₜ* P.level.GE` and `baseEquiv : D.base.G ≃ₜ* P.level.G`, with values
  \(\Psi(g)\) and \(\Psi(\mathrm{bc}(g))\) (`upperEquiv_val`, `baseEquiv_val`).
- `upperEquiv_action x`: \(\theta\) corresponds to the twisting automorphism
  `P.level.theta P.twist` (\(\sigma_A^{j'}\) on \(G_E\)).
- `upperEquiv_norm x`: the ordered norm of the level corresponds to `D.norm`.
- `upperEquiv_mem_level x`, `baseEquiv_mem_level x`: \(K_E\) corresponds to
  \(K_L^{\mathrm{hs}}\) and \(K\) to \(K_F\); `preimage_level_KE` states the first as an equality
  of sets.
- `isCompact_level_KE`, `isOpen_level_KE`: \(K_E\) is compact and open in \(G_E\).
- `locallyCompactSpace_level_GE`, `secondCountableTopology_level_GE`: \(G_E\) is locally compact
  and second countable.

`[NeZero n]` is assumed wherever the hyperspecial levels or the embedding are used.

## Proofs

`subgroupEquivOfIsEmbedding` restricts \(f\) to \(S\) (an embedding, bijective onto \(S\)), and the
inverse is continuous because \(f\) is inducing. `hasCompactPowers_map_iff` pulls a compact set
back along the closed embedding.

`mem_range_similitudeIntegralMap_iff`: an integral point has integral entries in its similitude
pairs since \(\breve{\mathcal O}\) is a subring. Conversely, integrality of \(G\) follows from
`generalLinear_mem_range_map` (entries of \(G\) and \(G^{-1}\)). For the multiplier,
\(\bigl(N(G^{-1})^\tau\bigr)G^\tau=N\,(GG^{-1})^\tau=N\cdot1\) by `revTranspose_mul`, and
\(\bigl(N^{-1}G^\tau\bigr)(G^{-1})^\tau=N^{-1}\cdot1\); reading the entry \((0,0)\) gives
\(N,N^{-1}\in\breve{\mathcal O}\), and `units_mem_range_map_of` applies.

Continuity of the Frobenius: it is \((G,N)\mapsto(\varphi(N)\cdot\tau(G),\varphi(N))\) with
\(\tau\) = `completedHermitianTwist F J`, continuous by `continuous_completedHermitianTwist`;
\(\varphi\) on units and the scalar matrices are continuous by `Continuous.units_map` and
`Units.continuous_iff`.

`ambientExtend_mem_KH_iff`: by `HasCompactPowers.iff_mem_integers` and `HasCompactPowers.pi_iff`,
an element of a product of local fields is integral in every component iff it has compact
powers; `D.coefficientExtend` is a closed embedding (`D.coefficientExtend_closed`), so
`hasCompactPowers_map_iff` transfers this, entry by entry, for the matrix and its inverse.

`mem_order_iff` is `forall_mem_integers_iff` (module
`Langlands.BaseChange.Unitary.SimilitudeFieldCompletedTopology`) entry by entry. With
`matrixPair_matrixUnit` (the coordinate pair of the matrix of \(g\) is the similitude pair of
\(\Psi(g)_r\)), applied to \(g\) and \(g^{-1}\), it gives `matrixUnit_mem_KH_iff`, and then
`groupMap_mem_KL_iff` with the two range criteria above.

`isEmbedding_matrixPair`: rearranging coordinates, a continuous map sends it to
\(Y\mapsto\) the entrywise `pairMap` of the matrix of \(Y\), an embedding by
`isClosedEmbedding_pairMap` and `IsEmbedding.matrix_map`; `IsEmbedding.of_comp` concludes.
`isEmbedding_groupMap`: the continuous map
\(x\mapsto\bigl((\text{similitudePair}(x_r))_r,(\text{similitudePair}(x_r^{-1}))_r\bigr)\)
composed with \(\Psi\) equals \(g\mapsto(E(X),E(X^{-1}))\) for the matrix \(X\) of \(g\) and
\(E\) the embedding above; this is an embedding since the matrix of \(g\) is a closed embedding
(`isClosedEmbedding_matrixUnit`) and \(u\mapsto(u,u^{-1})\) is an embedding of units
(`Units.isEmbedding_embedProduct`). Again `IsEmbedding.of_comp` concludes.

`upperEquiv` and `baseEquiv` apply `subgroupEquivOfIsEmbedding` with `mem_GE_iff` and `mem_G_iff`
(module `Langlands.BaseChange.Unitary.SimilitudeFieldLevel`), for the second along
`isClosedEmbedding_baseChange`. `upperEquiv_action` is `groupMap_action`; `upperEquiv_norm`
is `orderedNorm_hom`, since the level's norm is the ordered norm of its twisting automorphism.
`upperEquiv_mem_level` is `groupMap_mem_KL_iff`, and `baseEquiv_mem_level` adds
`baseChange_mem_upper_K_iff`. Compactness and openness of \(K_E\) transport those of
\(K_L^{\mathrm{hs}}\) along the homeomorphism; local compactness of \(G_E\) transports the
instance on \(G_L\); second countability of \(G_L\) comes from the inducing matrix map into the
units of a finite product of matrix algebras over local fields
(`Langlands.LocalFieldTopology.secondCountableTopology`).
