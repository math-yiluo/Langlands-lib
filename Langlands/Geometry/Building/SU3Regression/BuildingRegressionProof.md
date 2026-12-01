# The quasi-split `SU_3`: proof of the building regression statement

Module `Langlands.Geometry.Building.SU3Regression.BuildingRegressionProof`, namespace
`Langlands.Geometry.Building`.

## Content

`su3BuildingRegression : SU3BuildingRegressionStatement.{u}` proves the statement of the module
`Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`. That statement is the conjunction
of four statements about KP building data `D` of the quasi-split `SU_3`
(`HermitianRoot.SchemeModel.groupScheme F E H w hw`, middle index `Unit`) satisfying the group
axioms:

- `SU3RelativeRootsStatement`: the maximal split torus has rank one, the relative roots are
  `{±a, ±2a}`, and the group is not split;
- `SU3AffineRootsStatement`: the affine roots have the form of KP Corollary 3.2.6 at some point
  of the apartment, an unramified base point if `E/F` is unramified and a ramified base point
  if `E/F` is ramified;
- `SU3ReducedBuildingStatement`: every chamber is incident to exactly two vertices; if `E/F` is
  unramified, the vertices of the `G(F)`-orbit of an unramified base point are incident to
  `q³ + 1` chambers and the other vertices to `q + 1`; if `E/F` is ramified, every vertex is
  incident to `q + 1` chambers;
- `SU3DepthZeroQuotientsStatement`: the orders of the finite reductive quotients at vertices and
  chambers; the neutral special fibre at a vertex is connected reductive at the vertices of the
  orbit of an unramified base point when `E/F` is unramified, and at no other vertex.

### Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge University Press, 2023): §2.7
(printed pp. 108–110), Corollary 3.2.6 (printed p. 153), §3.2(f) (printed p. 156), Axiom 4.1.22
(printed pp. 163–164), Proposition 9.4.23 (printed p. 357) and Theorem 9.9.3(1) (printed
p. 380). `RootsAndBuilding.md` states the correspondence between each statement and the source.

## Proof

The theorem is the anonymous-constructor conjunction of the four proofs:

- `su3RelativeRoots` (module `Langlands.Geometry.Building.SU3Regression.RelativeRootsProof`);
- `su3AffineRoots` (module `Langlands.Geometry.Building.SU3Regression.AffineRootsProof`);
- `su3ReducedBuilding` (module `Langlands.Geometry.Building.SU3Regression.ReducedBuildingProof`);
- `su3DepthZeroQuotients` (module `Langlands.Geometry.Building.SU3Regression.DepthZeroProof`).

The module imports only `DepthZeroProof`, which imports the other three modules directly or
transitively. The
proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
