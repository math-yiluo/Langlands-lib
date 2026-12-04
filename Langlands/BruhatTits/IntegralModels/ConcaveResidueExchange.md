# Opposite-root exchange in the special fibre of a model at concave depth

Throughout, `d ≤ g` are real functions that are concave on `Φ ∪ {0}` and nonnegative there.
The cell factorization holds at `d` (`CellFactorizationAt`), and `M` is a smooth model of
`G(K)_{x,d}` over the maximal unramified integers `𝒪`, whose residue field `κ` is
algebraically closed. A subgroup `S` of `G(K)_{x,d}` is transported to the special fibre
points `M_κ(κ)` by `RootGroupFamily.transport M.integralPointMap M.reduction`, written `T(S)`.

## Auxiliary results

- `exists_concaveCellModels`: for every generic cocharacter and injective enumerations of the
  indivisible roots of both signs, there are smooth factor models (root blocks and torus) whose
  integral points map onto the factor sets at depth `d`. They come with model homomorphisms
  into `M` whose ordered multiplication is an open immersion. The factor models come from the
  depth-zero family (`exists_concaveFactorModel`), the homomorphisms from the extension
  property of smooth models, and openness from `isOpenImmersion_concaveCell` with the cell
  factorization at `d`.
- `exists_orderedPoints_eq_of_mem_range`: an integral section whose closed point lies in the
  range of an open ordered cell factors through the cell
  (`exists_section_lift_of_closedPoint_mem`), so it is an ordered product of sections of the
  factor models.
- `depthRootBlock_le_depthMoyPrasad`, `depthTorusImage_le_depthMoyPrasad`: the ray blocks and
  the torus term lie in `G(K)_{x,f}`.
- `depthDoubleFiltration_eq_depthRootBlock`: if `2a` is a root, the doubled-root term on the ray
  of `a` is the block of `2a`, since `4a` is not a root.

## Zero ray sum

`transport_mul_subset_rationalPointClosure_of_zero_ray`: for a root `c` with
`g(c) + g(-c) = 0`,

`T(U_{-c}) T(U_c) ⊆ closure (T(U_c) T(U_{-c}) T(Z_{g(0)}))`,

where `U_{±c}` are the blocks at depth `g` and the closure is the rational-point closure in the
special fibre.

The zero ray sum and nonnegativity of `g` on the roots give `g(c) = g(-c) = 0`. Concavity gives
`g(0) ≤ g(c) + g(-c) = 0`, hence `g(0) = 0`, and, when `±2c` are roots, `g(±2c) ≤ 2 g(±c) = 0`,
hence `g(±2c) = 0`. The bound `0 ≤ d ≤ g` on `Φ ∪ {0}` gives the same vanishing for `d` at those
of these indices that lie in `Φ ∪ {0}`. Take the smooth factor models `N_{±c}` of the blocks of `±c` at depth `g`, which
have geometrically connected fibres, with their homomorphisms into `M`. Their special fibres
are smooth and connected over `κ`, hence irreducible (`irreducibleSpace_of_smooth`).

Choose a generic cocharacter `μ` with `⟨c, μ⟩ < 0`, and let `Ω` be the inverse image, under the
projection of the special fibre to `M`, of the range of the open cell of `M` for `μ`. It is
open and contains the identity. Let `p` and `q` be residue points of `N_{-c}` and `N_c` whose
product `p q` in `M_κ` lies in `Ω`. Lift them to integral sections (smooth Henselian
reduction). The product `m` of their images in `M` has its closed point in the range of the
cell, so it is an ordered product of coarse factor sections. On generic points this is an
ordered cell product of blocks at depth `d`. `mul_mem_of_eq_orderedProduct_of_zero_ray` then
puts `m` in `U_c Z_{g(0)} U_{-c}`, and by transport and normalization of `T(U_{-c})` by the
torus term, `p q` lies in `T(U_c) T(U_{-c}) T(Z_{g(0)})`. The slicing lemma
`map_mul_map_mem_rationalPointClosure` extends this to all `p, q`. Every element of `T(U_{±c})`
is the image of a residue point of `N_{±c}`.

## All roots

`transport_mul_subset_rationalPointClosure` proves the same inclusion for every root `c`.

- If `g(c) + g(-c) = 0`, this is the zero ray case.
- If `g(c) + g(-c) > 0`, and `g(2c) + g(-2c) > 0` when `2c` is a root, the exact block exchange
  `depthRootBlock_mul_opposite_subset_of_pos` on the ray of `-c` transports
  (`RootGroupFamily.transport_mul_subset`).
- If `g(c) + g(-c) > 0`, `2c` is a root and `g(2c) + g(-2c) = 0`, then
  `twoFactorBlockExchange_closure` applies in `M_κ(κ)` with the rational Zariski topology
  (`LeviGluing.rationalTopology`). Each block is the set product of its ordinary and
  doubled-root terms, and products of transports are transports of products
  (`coe_transport_eq_mul`). The ordinary–ordinary, doubled–ordinary and ordinary–doubled
  exchanges are exact by `KPConcaveRayExchange`. The doubled–doubled exchange is the zero ray
  case at the root `2c`.

## Origin

These exchanges replace the tangent-space argument in the proof of Theorem 8.5.2 of Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), printed p. 313 (PDF p. 344), for the
fourth hypothesis of Lemma 8.5.4. The positive cases rest on the rank-one valuation estimates
in the proof of Lemma 7.3.11, printed pp. 249–250 (PDF pp. 280–281).
