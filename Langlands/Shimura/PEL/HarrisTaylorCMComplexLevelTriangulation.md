# Finite triangulations of the complex Harris levels

`Langlands.Shimura.PEL.HarrisTaylorCMComplexLevelTriangulation` concerns the
complex points of a level of the Harris CM tower after base change along an
embedding `φ : F̄ → ℂ`. Here `(cmHarrisComplexOverTower … φ).obj U` is that level
as a scheme over `Spec ℂ`, and `ArtinComparison.complexPoints` is the space of
its complex points with the scheme point topology.

## Main declarations

- `cmHarrisComplexLevel_isHProjective`: the complex level is H-projective over
  `Spec ℂ` (`Langlands.AlgebraicGeometry.IsHProjective`).
- `cmHarrisComplexLevel_finiteTriangulation htri`: given the Library statement
  `CompactRealAlgebraicTriangulationStatement` as the hypothesis `htri`, the space
  of complex points admits a finite triangulation
  (`Langlands.Topology.FiniteTriangulation`).
- `cmHarrisComplexLevel_t2Space`: the space of complex points is Hausdorff.

## Proof

The geometric level over `F̄` is H-projective by `cmGeometricOverTower_projective`.
The complex level is its pullback along `Spec ℂ → Spec F̄`, and H-projectivity is
stable under base change (`IsHProjective.of_isPullback`). The finite
triangulation then comes from `finiteTriangulation_complexProjectivePoints`
(`Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveAlgebraicModel`),
which embeds the complex points of an H-projective complex scheme as a compact
real algebraic set and applies the triangulation statement. H-projective
morphisms are proper, and the complex points of a proper complex scheme are
Hausdorff by `t2Space_schemePointTopology`.

## Source

The hypothesis `CompactRealAlgebraicTriangulationStatement` is the compact
real-algebraic case of Łojasiewicz's triangulation theorem for semi-analytic sets
(*Triangulation of semi-analytic sets*, 1964, Theorems 3 and 4, p. 464).
 
