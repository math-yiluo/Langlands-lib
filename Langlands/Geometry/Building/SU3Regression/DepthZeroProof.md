# The quasi-split `SU_3`: proof of the depth-zero statement

Module `Langlands.Geometry.Building.SU3Regression.DepthZeroProof`, namespace
`Langlands.Geometry.Building`.

## Content

Let `F` be a nonarchimedean local field with residue field `𝓀 = 𝓀[F]` of order `q`, `E/F` a
separable quadratic extension, and `D` a KP building datum of the quasi-split `SU_3`,
`G = HermitianRoot.SchemeModel.groupScheme F E H w hw` with middle index `Unit`, satisfying the
group axioms (`D.SatisfiesGroupAxioms`). For a building facet `x`, `#Ḡ_x(𝓀)` is
`Nat.card (D.reductiveQuotientPoints x)`, the number of `𝓀`-points of the specified reductive
quotient of the neutral special fibre at `x`.

- `su3_card_reductiveQuotientPoints_vertex`: let `y` be a vertex of the reduced building lying
  in the building facet `x`, suppose that exactly `c ≠ 0` chambers have `y` in their closure
  (`D.base.buildingFacetClosure`), and that every chamber `C` has `#Ḡ_C(𝓀) = m`. Then
  `#Ḡ_x(𝓀) = m · (c − 1) · c`.
- `su3DepthZeroQuotients : SU3DepthZeroQuotientsStatement.{u}` proves the statement of the
  module `Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`:
  - unramified `E/F` (`IsUnramifiedLocalQuadratic F E`), unramified base point `x₀`
    (`D.base.IsUnramifiedSU3BasePoint x₀`), vertex `y ∈ x` in the `G(F)`-orbit of
    `D.base.apartmentMap x₀`: the neutral special fibre at `x` is connected reductive and
    `#Ḡ_x(𝓀) = q³(q² − 1)(q³ + 1)`;
  - unramified `E/F`, any other vertex: the neutral special fibre is not connected reductive
    and `#Ḡ_x(𝓀) = q(q² − 1)(q + 1)`;
  - unramified `E/F`, chamber `C`: `#Ḡ_C(𝓀) = q² − 1`;
  - ramified `E/F` (`IsRamifiedLocalQuadratic F E`), every vertex: the neutral special fibre is
    not connected reductive and `#Ḡ_x(𝓀) = q(q² − 1)`;
  - ramified `E/F`, chamber `C`: `#Ḡ_C(𝓀) = q − 1`.

### Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge University Press, 2023):
the groups `G_v` at the vertices before Corollary 3.2.6 and the corollary itself (printed
pp. 152–153), and the shape of the tree in §3.2(f) (printed p. 156); Axiom 4.1.22 (printed
pp. 163–164) for the reductive quotients; Proposition 9.4.23
(printed p. 357) for their relative root data; Theorem 9.9.3(1) (printed p. 380) for
reductivity exactly at the hyperspecial vertices. The paragraph *Origin of the numbers* of
`RootsAndBuilding.md` derives the orders from the Bruhat decomposition of the rank-one group
`Ḡ_x(𝓀)`:

```text
#Ḡ_x(𝓀) = #Z̄(𝓀) · #Ū(𝓀) · (#Ū(𝓀) + 1),
```

with `#Ū(𝓀) + 1` the number of chambers at `x` and `Z̄` the chamber quotient. The proof below
uses the same formula, obtained in the Library from indices of subgroups of `G(F)` rather than
from the structure of `Ḡ_x`.

## Proof

### `su3_card_reductiveQuotientPoints_vertex`

1. The affine roots of `D` carry a rank-one chart `T` (`su3_nonempty_rankOneChart`, module
   `Langlands.Geometry.Building.SU3Regression.ApartmentCharts`), and the character lattice of
   the maximal split torus has rank `1` (first clause of `su3RelativeRoots`, module
   `Langlands.Geometry.Building.SU3Regression.RelativeRootsProof`).
2. Since `c ≠ 0`, some chamber `C` has `y` in its closure (`Set.nonempty_of_ncard_ne_zero`).
3. `KPBuildingDatum.card_reductiveQuotientPoints_vertex` (module
   `Langlands.Geometry.Building.DepthZero.RankOneVertexQuotientOrder`) gives
   `#Ḡ_x(𝓀) = #Ḡ_C(𝓀) · (c − 1) · c`, with `c` the number of elements of
   `D.base.chambersThrough y`. Its hypothesis, that `G(F)_{C,0+} ∩ G(F)_{C',0+} ⊆ G(F)_{x,0+}`
   for every other chamber `C'` at `y`, is `rankOneOppositeChambersPositive` (module
   `Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersProof`) applied with the rank
   of step 1.
4. Replace `#Ḡ_C(𝓀)` by `m` and unfold `chambersThrough` to the set of the hypothesis on `c`.

### `su3DepthZeroQuotients`

Fix `F`, `E`, `H`, `w`, `hw`, `D` and `hD : D.SatisfiesGroupAxioms`. The proof combines four
results proved in the Library:

- `su3ReducedBuilding` (module `Langlands.Geometry.Building.SU3Regression.ReducedBuildingProof`):
  the number of chambers at a vertex is `q³ + 1` in the orbit of `x₀` and `q + 1` at the other
  vertices (unramified case), and `q + 1` at every vertex (ramified case);
- `su3ChamberQuotientOrder` (module
  `Langlands.Geometry.Building.SU3Regression.ChamberQuotientOrderProof`): `#Ḡ_C(𝓀) = q² − 1`
  (unramified) and `q − 1` (ramified) at every chamber; these are the two chamber clauses of the
  statement;
- `su3VertexNonReductive` (module
  `Langlands.Geometry.Building.SU3Regression.VertexNonReductiveProof`): the neutral special fibre
  is not connected reductive at the vertices outside the orbit of `x₀` (unramified case) and at
  every vertex (ramified case);
- `su3HyperspecialReductive` (module
  `Langlands.Geometry.Building.SU3Regression.HyperspecialReductiveProof`): it is connected
  reductive at the vertices of the orbit of `x₀` (unramified case).

The order at a vertex is `su3_card_reductiveQuotientPoints_vertex` with the chamber count `c`
from `su3ReducedBuilding` (so `c = n + 1 ≠ 0` and `c − 1 = n`) and the chamber order `m` from
`su3ChamberQuotientOrder`:

- unramified, orbit of `x₀`: `(q² − 1) · q³ · (q³ + 1) = q³(q² − 1)(q³ + 1)`, by `ring`;
- unramified, other vertex: `(q² − 1) · q · (q + 1) = q(q² − 1)(q + 1)`, by `ring`;
- ramified: `(q − 1) · q · (q + 1) = q(q² − 1)`. The subtractions are in `ℕ`, so the proof
  writes `q = k + 1` (`q ≥ 1` because `𝓀[F]` is finite and nonempty), rewrites
  `(k + 1)² − 1 = k(k + 2)`, and concludes by `ring`.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
