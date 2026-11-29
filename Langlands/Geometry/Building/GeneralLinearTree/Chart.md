# A coordinate on the apartment of building data of `GL_2`

Module `Langlands.Geometry.Building.GeneralLinearTree.Chart`, namespace
`Langlands.Geometry.Building.GeneralLinearTree`.

For a nonarchimedean local field `F` and building data
`D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))` satisfying the
one-group axioms (`D.SatisfiesGroupAxioms`), this module identifies the apartment of `D` with
the real line and derives the combinatorics of the reduced building used for the tree of `GL_2`
(Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, Example 1.5.10 and §15.1). These are
supporting lemmas; the module states no target proposition.

## The apartment of the diagonal torus

For `A : KPApartmentData (diagTorus F 2) (localFieldOrder F)` and an affine isomorphism
`E : X ≃ᵃ[ℝ] A.Apartment`:

- `rootValue_two_eq`: every root value `c_{kl}(x)` equals `z_k − z_l` with
  `z = (c_{01}(x), 0)`; `rootValue_eq_intCast_sub` rewrites this for `c_{01}(x) = n ∈ ℤ` with
  `y = (0, −n)`.
- `coord_injective`, `coord_surjective`: `z ↦ c_{01}(E z)` is a bijection `X → ℝ`.
- `affineRoot_apply_coord`, `exists_affineRoot_coord`, `exists_affineRoot_neg_coord`: when the
  affine roots `Ψ` on `X` transport to those of `A`, they are exactly the functions
  `±c_{01}(E ·) + m` with `m ∈ ℤ` (each sign and each `m` occurs).
- `isVertex_iff_coord`: the vertices for `Ψ` are the points with `c_{01}(E z) ∈ ℤ`.

The proofs evaluate the Library's description of the affine roots of the diagonal apartment
(`affineRoot_apply_eq`, `exists_affineRoot_eq`, `isVertex_iff`) on `Fin 2`.

## `diag(1, ϖ^n)` and `GL_2(𝒪_F)`

- `diagPow n` is the rational point with matrix `diag(1, ϖ^n)`, where
  `ϖ = SplitTorusValuation.uniformizerUnit F`; `uniformizerDiag_eq` identifies it with the
  diagonal `uniformizerDiag (0, −n)` of the depth-zero files; `diagPow_add`, `diagPow_zero`,
  `diagPow_neg`.
- `integralK` is the group of integral points of the standard model
  `GeneralLinear.standardIntegralModel 𝒪[F] F (Fin 2)`, that is `GL_2(𝒪_F)`.
- `eq_zero_of_map_conj_diagPow_eq`: if conjugation by `diag(1, ϖ^k)` maps `GL_2(𝒪_F)` onto
  itself then `k = 0`. Proof: conjugation sends the transvections `1 + E_{01}` and `1 + E_{10}`
  of `GL_2(𝒪_F)` (`transvectionPoint_one_mem_integralK`) to the transvections with entries
  `ϖ^{-k}` and `ϖ^{k}` (`conj_diagPoint_transvectionPoint`); both must be integral
  (`mem_integer_of_transvectionPoint_mem`), so `−k ≥ 0` and `k ≥ 0` by
  `localFieldOrder_nonneg_iff`.

## Charts

`TreeChart D` bundles

- a coordinate `coord : D.base.Apartment → ℝ`, bijective;
- the affine roots of `D` are the functions `s · coord + m` with `s = ±1`, `m ∈ ℤ`, and both
  `coord + m` and `−coord + m` are affine roots for every `m ∈ ℤ`;
- the vertices of the apartment are the points with integral coordinate;
- an element `g₀` of `G(F)` such that for `coord z = n`, every `h ∈ G(F)` and every building
  facet `x` with `x = {h · z}`, the parahoric is
  `D.parahoric x = h g₀⁻¹ diag(1, ϖ^n) · GL_2(𝒪_F) · (h g₀⁻¹ diag(1, ϖ^n))⁻¹`.

`nonempty_treeChart` constructs a chart from `D.SatisfiesGroupAxioms`. It conjugates the
maximal split torus of `D` to the diagonal torus by some `g₀`
(`maximalSplitTorusConjugacy`), transports `D` along this conjugacy
(`ValuationBuildingData.basedApartmentEquiv`, `transportedRoots_basedApartmentEquiv`) and takes
`coord = c_{01}` on the transported diagonal apartment. For the parahoric it uses
`D.parahoric x = (pointwise fixer of x) ⊓ (zero subgroup)`
(`parahoric_eq_pointwiseFixer_inf`), the zero-fixer generators of the transported data, the
identification of the fixer of a vertex with integral root values with
`diag(1, ϖ^n) GL_2(𝒪_F) diag(1, ϖ^n)⁻¹` (`nonnegativeRootSubgroup_singleton_eq_of_intCast_sub`),
and transports the result back by conjugation by `g₀⁻¹`.

## Consequences of a chart

In namespace `TreeChart`, for a chart `T`:

- `forall_affineRoot_ne_zero_iff`: a point lies on no root hyperplane iff its coordinate is not
  an integer.
- `mem_facetClosure_isVertex_iff`: for `coord x ∉ ℤ`, the vertices in the closure of the facet
  of `x` are the points with coordinates `⌊coord x⌋` and `⌊coord x⌋ + 1`. The proof bounds a
  vertex by the two affine roots `coord − ⌊coord x⌋` and `−coord + ⌊coord x⌋ + 1`, positive at
  `x`; conversely, at a point `y` with integral coordinate `k` and `|coord x − k| < 1`, every
  affine root nonzero at `y` has absolute value at least `1` there, hence the same sign at `x`.
- `buildingFacetVertices_eq_pair`: the vertex set (`buildingFacetVertices`) of the chamber
  `h · facet(x)` is `{h · a, h · b}` for points `a`, `b` with coordinates `⌊coord x⌋`,
  `⌊coord x⌋ + 1`, by `ValuationBuildingData.buildingFacetVertices_eq_image` and the previous
  item.
- `exists_buildingFacetVertices_eq_of_isChamber`: every chamber `C` of the reduced building has
  vertex set `{h · a, h · b}` with `coord a = n`, `coord b = n + 1` for some `h`, `n`.
- `exists_isChamber_buildingFacetVertices_eq`: conversely, for every `h` and points `a`, `b` with
  coordinates `n`, `n + 1` there is a chamber with vertex set `{h · a, h · b}` (the chamber of
  the point with coordinate `n + 1/2`).
- `eq_of_parahoric_eq`: two vertices `v`, `w` whose vertex facets have the same parahoric are
  equal. Proof: put `v = h · a`, `w = h · b` in one translated apartment
  (`nonempty_pairApartmentPresentation`); with `coord a = n`, `coord b = m` the chart gives
  parahorics conjugate to `GL_2(𝒪_F)` by `h g₀⁻¹ diag(1, ϖ^n)` and `h g₀⁻¹ diag(1, ϖ^m)`, so
  `diag(1, ϖ^{m−n})` normalizes `GL_2(𝒪_F)`, hence `m = n` by
  `eq_zero_of_map_conj_diagPow_eq`, and `a = b`.
