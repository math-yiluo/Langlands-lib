# Pointwise rank of presentations of free analytic sheaves of modules

Module `Langlands.Cohomology.ArtinComparison.AnalyticPresentationRank`, namespace
`Langlands.Cohomology.ArtinComparison`. It instantiates the test-module argument of
`PresentationPointwiseRank` on the complex points of a complex scheme `R`. The constructions are
internal to the Library.

## The module of all functions

- `complexFunctionPresheaf R` is the presheaf of all complex-valued functions on the space
  `complexPoints R`, with pointwise ring operations and restriction by composition.
- `complexFunctionSheaf R` is the same presheaf as a sheaf. Its sheaf condition is Mathlib's
  `TopCat.Presheaf.toTypes_isSheaf`, transported along the forgetful functor.
- `complexHolomorphicToFunctions R` includes the scalar holomorphic functions
  `complexHolomorphicSheaf R` into all functions.
- `complexFunctionModule R` is the sheaf of all functions, viewed as a module over the
  holomorphic functions through `analyticAlgebraModule`.

## Evaluation over an open set

Fix an open `V` of the complex points.

- `complexFunctionEval V` identifies morphisms from the unit to the restriction of
  `complexFunctionModule R` to `V` with functions `V → ℂ`. It uses `unitHomAddEquiv` from
  `FreeModuleMatrices`.
- `holomorphicValue V e` is the holomorphic function on `V` by which an endomorphism `e` of the
  unit module multiplies. `holomorphicValue_scalarEnd` says that multiplication by `a` has value
  `a`, and `complexFunctionEval_comp` is the multiplication rule required by the test-module
  argument.

## Main result

`rank_holomorphicValue_add_eq_card`: suppose a sheaf of modules over the holomorphic functions on
`V` is the cokernel of the morphism of free modules with matrix `Φ` and is free of rank `d`.
Then at every point `y` of `V` the complex matrix `(holomorphicValue V (Φ i k) y)` has rank
`|I| - d`. This is `rank_add_eq_card_of_freeIso` applied to `complexFunctionEval V`.
