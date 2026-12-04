# Restriction of scalars for sheaves of modules

For a ring homomorphism `f : K →+* L`, `functor f` sends a sheaf of `L`-modules on a
topological space to the sheaf of `K`-modules with the same sections, composing with Mathlib's
`ModuleCat.restrictScalars f`. The sheaf condition is inherited because both module categories
have the same underlying sets (`isSheaf_comp`, through `TopCat.Presheaf.isSheaf_iff_isSheaf_comp`
for the forgetful functors). The functor is additive (`functor_additive`).

- `map_exact`: restriction of scalars preserves exactness of short complexes of sheaves, since
  exactness is checked locally on sections (`TopologicalLocalExactness.exact_iff_locally`) and
  the sections and maps are unchanged.
- `isFlasque`: restriction of scalars preserves flasqueness, since surjectivity of restriction
  maps does not depend on the scalars.
