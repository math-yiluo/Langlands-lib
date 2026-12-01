# The reduced building of the quasi-split `SU_3`: proof

Module `Langlands.Geometry.Building.SU3Regression.ReducedBuildingProof`, namespace
`Langlands.Geometry.Building`.

## Content

`su3ReducedBuilding : SU3ReducedBuildingStatement.{u}` proves the statement of the module
`Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`. Let `F` be a nonarchimedean local
field with `q = #𝓀[F]`, `E/F` a separable quadratic extension, and `D` a KP building datum of
the quasi-split `SU_3`, `HermitianRoot.SchemeModel.groupScheme F E H w hw` with middle index
`Unit`, satisfying the group axioms. In the reduced building of `D`, with a vertex `y` incident
to a chamber `C` when `y ∈ D.base.buildingFacetClosure C`:

- every chamber is incident to exactly two vertices;
- if `E/F` is unramified (`IsUnramifiedLocalQuadratic F E`) and `x₀` is an unramified base
  point (`D.base.IsUnramifiedSU3BasePoint x₀`), every vertex in the `G(F)`-orbit of
  `D.base.apartmentMap x₀` is incident to exactly `q³ + 1` chambers, every other vertex to
  exactly `q + 1` chambers, and of the two vertices of a chamber exactly one lies in that orbit;
- if `E/F` is ramified (`IsRamifiedLocalQuadratic F E`), every vertex is incident to exactly
  `q + 1` chambers.

### Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge University Press, 2023),
§3.2(f), printed p. 156: the reduced building of the quasi-split `SU_3` is a tree whose vertices
have valencies `q³ + 1` and `q + 1` (unramified case), resp. `q + 1` (ramified case). The number
of chambers at an apartment vertex `x` is `1 + [U_ψ : U_{ψ+}]`, where `ψ` is the affine
functional with derivative `a` vanishing at `x` (`ncard_chambers_apartment_vertex_eq`, module
`Langlands.Geometry.Building.RankOneVertexChamberCount`), and KP Lemma 3.2.5, printed
pp. 150–151, computes these indices.

## Proof

The proof is one application. Fix `F`, `E`, `H`, `w`, `hw`, `D` and
`hD : D.SatisfiesGroupAxioms`.

1. `su3_reducedBuilding_of_index D hD hidx` (module
   `Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts`) proves the three clauses
   of the statement for `D`, given the hypothesis `hidx`: for every relative root `b` and every
   affine function `ψ` on the apartment with derivative `b`,
   `[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂)` with the exponents of KP Lemma 3.2.5 (written with
   `D.base.affineRootGroup` and `D.base.apartment.affineRootGroupPlus`). That module counts the
   chambers at a vertex through the Iwahori decomposition and the rank-one charts of the
   apartment (`unramifiedSU3Chart`, `ramifiedSU3Chart` of
   `Langlands.Geometry.Building.SU3Regression.ApartmentCharts`).
2. `hidx` is the conclusion of `su3RootGradedIndex : SU3RootGradedIndexStatement.{u}` (module
   `Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof`) applied to the valuation
   building data `D.base.toValuationBuildingData` underlying `D`; the statement
   `SU3RootGradedIndexStatement` quantifies over every valuation building data of the group, so
   no hypothesis on `D` beyond those of the target is needed.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
