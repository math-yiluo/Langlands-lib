# Reduction of the split torus parts for one covering

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`. The
module `Langlands.Covering.CentralCoverPerCoveringStatements` splits the smooth
form of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
Theorem 2.3 (1), (3), (4), (6), for `π` into fixed-level parts
(`CoverSmoothFixedLevelFor`) and split torus parts (`CoverSmoothTorusFor`), and
states the reduction `CoverSmoothTorusReductionStatement`: the `K∞`-finite
theorem on all finite central coverings (`CoverEisensteinTheoremStatement` of
`Langlands.Covering.CentralCoverEisensteinStatements`), the fixed-level parts
for `π`, local Fréchet meromorphy of the fixed-level intertwining continuation
for `π` (`CoverSmoothIntertwiningFrechetFixedLevelFor`) and the common domains
of holomorphy for the compact-finite torus sections of `π`
(`CoverTorusCommonDomainStatementFor`) imply the split torus parts for `π`.

This module proves the reduction (`coverSmoothTorusReduction`).

## Trivial adelic groups

- `subsingleton_adelicGroupPoints_of_isClosedSubgroup`: a closed matrix
  embedding of size zero forces `G(𝔸)` to be trivial (the point matrices are
  injective, `pointMatrix_injective` of
  `Langlands.GroupScheme.MatrixRepresentationRationalPoints`).
- `hasModerateGrowth_iff_of_subsingleton`: on a trivial `G(𝔸)`, moderate growth
  is boundedness, whatever the matrix representation.
- `coverSmoothTorusSections_eq_of_subsingleton`: hence on a trivial `G(𝔸)` the
  smooth torus sections do not depend on the matrix representation.

## Torus parts

- `exists_eisensteinGerms_of_mem_coverSmoothTorusSections`: the fixed-level
  Eisenstein part gives every smooth torus section a continuation of its
  Eisenstein series with local germs in spaces of uniform moderate growth, at
  the level and ideal of `exists_level_of_mem_coverSmoothTorusSections`
  (`Langlands.Covering.CentralCoverTorusReductionLevels`).
- `coverSmoothIntertwiningTorus_of_pos`: for a closed matrix embedding of
  positive size, the intertwining torus part for given parabolic and inducing
  data: the continuation from `coverSmoothIntertwiningTorus_continuation`
  (`Langlands.Covering.CentralCoverTorusIntertwiningReduction`); the functional
  equation from `coverSmoothTorus_functionalEquation`
  (`Langlands.Covering.CentralCoverTorusFunctionalEquation`), whose inputs are
  the `K∞`-finite functional equation and intertwining continuation, the
  Eisenstein germs above for `P` and for `Q`, the intertwining germs of the
  Fréchet fixed-level part, and the common domain for the intertwining
  operator; and root-hyperplane singularities section by section from the
  fixed-level intertwining part
  (`CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem`).
- `coverSmoothTorusReduction`: `CoverSmoothTorusReductionStatement`. The
  Eisenstein torus part is `coverSmoothEisensteinSeriesTorusFor`
  (`Langlands.Covering.CentralCoverTorusEisensteinReduction`). For the
  intertwining torus part with a matrix embedding of positive size apply
  `coverSmoothIntertwiningTorus_of_pos`. For size zero, `G(𝔸)` is trivial;
  `exists_positiveMatrixEmbedding_of_isClosedSubgroup`
  (`Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding`) provides a
  closed embedding of positive size, the positive case applies to it, and the
  smooth torus sections for the two embeddings coincide.
