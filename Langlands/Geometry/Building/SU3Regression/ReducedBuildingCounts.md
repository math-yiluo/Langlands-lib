# The quasi-split `SU_3`: chambers through the vertices of the reduced building

Module `Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts`, namespace
`Langlands.Geometry.Building`.

For a KP building datum `D` of the Library's quasi-split `SU_3`
(`HermitianRoot.SchemeModel.groupScheme F E H w hw`) satisfying `D.SatisfiesGroupAxioms`, this
module derives the three clauses of `SU3ReducedBuildingStatement` (Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach*, §3.2(f), printed p. 156) from one hypothesis `hidx` on root groups.

The hypothesis `hidx` gives the indices `[U_ψ : U_{ψ+}]` of the filtration of the root groups
(KP Lemma 3.2.5, stated on printed p. 150, and Corollary 3.2.6, printed p. 153). For every
relative root `b` and every affine functional `ψ` on the apartment with derivative `b`,

```text
[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂),
```

where `q = Nat.card 𝓀[F]`. Here `e₁` is `0` if `ψ` is not an affine root; otherwise it is `2` if
`2b` is a root and `E/F` is unramified, and `1` if not. `e₂` is `1` if `2b` is a root and `2ψ`
is an affine root, and `0` otherwise. The hypothesis is this formula for the valuation building
data `D.base`.

The results below are stated under `hidx`. The module states no target proposition.

## Generic lemmas in a rank-one chart

In namespace `ValuationBuildingData`:

- `RankOneChart.not_mem_of_apply_eq`: an affine function `κ (coord − t₀)` with `t₀ ∉ ℤ` is not
  an affine root, since every affine root vanishes at an integral coordinate.
- `smul_eq_smul_of_surjective`: `k • f = k' • f` with `f` a surjective linear form implies
  `k = k'`.
- `rootForm_eq_smul_cases`: if the relative roots are `{a, -a, 2a, -2a}` and
  `rootForm b = k • rootForm a`, then `(b, k)` is one of `(a, 1)`, `(-a, -1)`, `(2a, 2)`,
  `(-2a, -2)`.
- `RankOneChart.exists_vertices_of_isChamber`: a chamber `g · (k, k + 1)` of the reduced building
  has exactly the vertices `g · p` and `g · p'`, with `coord p = k` and `coord p' = k + 1`
  (`buildingFacetVertices_eq_image`, `RankOneChart.facetClosure_vertices_eq_pair`).
- `RankOneChart.exists_vertex_repr`: every vertex of the reduced building is `g · x` for an
  apartment point `x` with integral coordinate.

## Building data of `SU_3`

- `not_isUnramifiedLocalQuadratic_of_isRamified`: the two cases of `E/F` exclude each other.
- `su3_ncard_chambers_apartment_vertex_unramified`: let `E/F` be unramified, `x₀` an unramified
  base point, and `x` the apartment point with coordinate `n` in the chart
  `2 · rootForm a (· −ᵥ x₀)` (`unramifiedSU3Chart`). Then `apartmentMap x` lies in the closure of
  `q³ + 1` chambers if `n` is even and of `q + 1` chambers if `n` is odd. Proof:
  1. Apply `ParahoricBuildingData.ncard_chambers_apartment_vertex_eq` with `c = ½` and
     `ψ = rootForm a (· −ᵥ x)`. The Tits system and the Iwahori decomposition come from
     `D.SatisfiesGroupAxioms`.
  2. `ψ(x₀) = −n/2`, so `ψ` is an affine root iff `n` is even. `2ψ` is always an affine root
     (`IsUnramifiedSU3BasePoint`). So `hidx` gives `[U_ψ : U_{ψ+}] = q³` or `q`.
  3. For `0 < r < ½`, neither `ψ + r` nor `2(ψ + r)` is an affine root, so `hidx` gives index
     `1`. That is the absence of jumps needed in step 1.
- `su3_ncard_chambers_apartment_vertex_ramified`: if `E/F` is ramified and `x₀` is a ramified
  base point for `a` (chart `4 · rootForm a (· −ᵥ x₀)`, `ramifiedSU3Chart`), every apartment
  vertex lies in the closure of `q + 1` chambers. Here `ψ(x₀) = −n/4`. The description of the
  affine roots in `IsRamifiedSU3BasePoint` shows that `ψ` is an affine root iff `n` is even, and
  `2ψ` iff `n` is odd, so the exponent is always `1`. To exclude the other derivatives, the
  proof writes the root forms of `±a` and `±2a` as scalar multiples of `rootForm a` and compares
  the scalars with `smul_eq_smul_of_surjective`. The gap condition is checked as before, with
  `c = ¼`.
- `su3_ncard_chambers_vertex_unramified`, `su3_ncard_chambers_vertex_ramified`: the same counts
  for every vertex `g · x` of the reduced building, by `ncard_chambers_smul`. The ramified
  version takes the base point from `su3AffineRoots`.
- `su3_mem_orbit_iff_unramified`: for `E/F` unramified, `g · x` lies in the `G(F)`-orbit of
  `apartmentMap x₀` iff the coordinate `n` of `x` is even. If `n = 2j`, an element of `N(F)`
  translating the coordinate by `2j` (`exists_normalizer_coord_translation`) maps `x₀` to `x`.
  If `n` is odd, the point has `q + 1` chambers while `x₀` has `q³ + 1`, and `q³ ≠ q` since
  `q ≥ 2`.
- `su3_reducedBuilding_of_index`: under `hidx`, the conclusion of `SU3ReducedBuildingStatement`
  for `D`:
  - every chamber has two vertices (`su3_ncard_vertices_of_isChamber`);
  - for `E/F` unramified and every unramified base point `x₀`, the counts `q³ + 1` (vertices of
    the orbit of `x₀`) and `q + 1` (other vertices);
  - of the two vertices `g · p`, `g · p'` of a chamber, with coordinates `k` and `k + 1`,
    exactly one lies in the orbit of `x₀`;
  - for `E/F` ramified, the count `q + 1` at every vertex.
