# The split torus Eisenstein part for one covering

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`. The
module `Langlands.Covering.CentralCoverPerCoveringStatements` splits the smooth
Eisenstein statement for `π` into a fixed-level part
(`CoverSmoothEisensteinSeriesFixedLevelFor`: continuation and root-hyperplane
singularities for the sections of one finite level annihilated by one ideal of
finite codimension in the enveloping center) and a split torus part
(`CoverSmoothEisensteinSeriesTorusFor`: for split torus inducing data `(H, χ)`,
continuation with one domain of holomorphy for all smooth torus sections, of
every finite level, and root-hyperplane singularities). It also states
`CoverTorusEisensteinCommonDomainStatementFor`: one domain of holomorphy for the
Eisenstein series of all compact-finite torus sections.

This module proves that the fixed-level part and the common-domain statement
together give the split torus part.

## Values of uniform moderate growth

- `UniformGrowthFrechetSpace.hasModerateGrowth_toFun`: an element of
  `UniformGrowthFrechetSpace … R L` has moderate growth (`HasModerateGrowth`):
  the bound for the identity operator is a bound `C ‖π x‖^R`.
- `UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun`: an
  element of such a space of finite level `L` whose underlying function is
  center-finite is a smooth automorphic function for `σ(G(F))`
  (`IsCoverSmoothAutomorphicFunctionOn` of
  `Langlands.Covering.CentralCoverSmoothEisensteinStatements`): it is left
  invariant, smooth (`UniformGrowthFrechetSpace.isSmoothFunction_toFun` of
  `Langlands.Covering.CentralCoverTorusCenterFinite`), center-finite and of
  moderate growth.

## Torus part

- `coverSmoothEisensteinSeriesTorusFor`: for a finite central covering `π`
  with rational lift `σ`, `CoverSmoothEisensteinSeriesFixedLevelFor` and
  `CoverTorusEisensteinCommonDomainStatementFor` imply
  `CoverSmoothEisensteinSeriesTorusFor`.

Proof. Fix the parabolic, torus and inducing data.

1. Every smooth torus section `φ` lies in the sections of some finite level
   `L` annihilated by some ideal `J` of finite codimension
   (`exists_level_of_mem_coverSmoothTorusSections` of
   `Langlands.Covering.CentralCoverTorusReductionLevels`). The fixed-level
   part applied to `L` and `J` gives a continuation `c₁(φ)` with a domain
   `D₁(φ)`, with smooth automorphic (hence center-finite) values and local
   meromorphic germs in spaces of uniform moderate growth, and root-hyperplane
   singularities for these sections.
2. `exists_coverTorusEisensteinContinuation` of
   `Langlands.Covering.CentralCoverTorusEisensteinAssembly`, with these
   continuations and the common-domain statement, gives continuations `E'(φ)`
   with one domain `D`, local germs in spaces of uniform moderate growth,
   values in such spaces at points of `D`, and center-finite values on
   `D ∩ D₁` for some `D₁` open and dense in coordinates.
3. Center-finiteness then holds at every point of `D`
   (`forall_isCenterFinite_of_frechetGerms` of
   `Langlands.Covering.CentralCoverTorusCenterFinite`), so by the previous
   section the values at points of `D` are smooth automorphic functions. This
   is the continuation part of `CoverSmoothEisensteinSeriesTorusFor`.
4. Root-hyperplane singularities are a condition on each section separately;
   for `φ` they come from the fixed-level part at the level of step 1
   (`CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem` of
   `Langlands.Covering.CentralCoverTorusReductionLevels`).
