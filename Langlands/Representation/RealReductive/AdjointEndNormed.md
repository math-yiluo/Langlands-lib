# A normed algebra structure on the endomorphisms of a complex vector space

Module `Langlands.Representation.RealReductive.AdjointEndNormed`, namespace
`Langlands.RealReductive.AdjointEnd`.

Let `L` be a finite-dimensional complex vector space. The adjoint group
`Langlands.RealReductive.innerAutomorphismGroup L` and the exponentials
`Langlands.RealReductive.expAd L X` (module `InnerType`) use the module topology
`moduleTopology ℂ (Module.End ℂ L)`. This module gives `Module.End ℂ L` normed structures with
exactly that topology, so that the analysis of Mathlib and the closed-subgroup theorem of
`Langlands.LinearLieGroup` (which needs a complete normed real algebra) apply.

## Definitions

- `matrixNormedRing L`, `matrixNormedAlgebra L`: the norm `‖T‖` of the matrix of `T` in the basis
  `Module.finBasis ℂ L`, for the operator norm `Matrix.linftyOpNormedRing`, as in
  `Langlands.RealReductive.isUnit_exp_of_moduleTopology`.
- `moduleTopology_eq_matrix`: its metric topology is the module topology (a finite-dimensional
  normed complex space carries the module topology, `isModuleTopologyOfFiniteDimensional`).
- `normedRing L`: the same norm, with the topology replaced by the module topology
  (`MetricSpace.replaceTopology`), so that `normedRing_topology` holds by `rfl`.
- `normedAlgebra L`: the complex normed algebra structure; `completeSpace`: completeness.
- `normedAlgebraReal L` (for `L` a real vector space with compatible scalars,
  `[IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]`): the real normed algebra structure with the real
  scalars of the algebra `Module.End ℂ L` over `ℝ`; `r • T = (r : ℂ) • T` gives
  `‖r • T‖ ≤ |r| ‖T‖`. `normedSpaceReal L` is its normed space, and `finiteDimensionalReal` gives
  finite-dimensionality over `ℝ` (`Module.Finite.trans`).

These are definitions, not instances. A module using them installs them locally, and installs
`normedSpaceReal` with a priority above Mathlib's `NormedSpace.complexToReal`: that instance
would give a real scalar action on `Module.End ℂ L` that is equal to, but not definitionally the
same as, the action of the algebra `Module.End ℂ L` over `ℝ`.
