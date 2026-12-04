# Cohomology of complete cochains and their finite reductions

`Langlands.Cohomology.InverseLimit.AdicCochains` (namespace
`Langlands.Cohomology.DivisibleSystem`) shows that the homology of a complex of
modules that are complete for a principal ideal `(ℓ)` is the inverse limit of
the homologies of its reductions modulo `ℓ^r`, when all the reductions are
finite. Here `R` is a commutative ring, `ℓ` a natural number, and the reduction
tower `reductionTower ℓ` of an object is the Library tower of cokernels of
multiplication by `ℓ^r` (`Langlands.Cohomology.DivisibleSystem.ReductionLimit`).

## Main declarations

- `isLimitReductionConeModule ℓ hM`: for an `R`-module `M` that is
  `(ℓ)`-adically complete, the cone of projections from `M` to its reductions is
  a limit cone.
- `isLimitReductionConeComplex ℓ K hK`: for a homological complex `K` of
  `R`-modules whose terms are `(ℓ)`-adically complete, the cone of projections
  from `K` to its reduction tower is a limit cone.
- `reductionCohomologyLimitIso ℓ K hcomplete hfinite i`: if every term of `K`
  is `(ℓ)`-adically complete and every reduction of every term is finite as a
  set, the limit of the degree-`i` homologies of the reduction tower is
  isomorphic to the degree-`i` homology of `K`.

## Proof

The module case is the Library reduction-limit theorem for representations
(`isLimitReductionCone`) applied to the trivial representation of the trivial
group, followed by the forgetful functor to modules, which preserves these
limits (`isLimitReductionConeMap`). Evaluation of complexes in one degree
commutes with the reduction tower and its projections
(`reductionTowerCompIso`, `mapReductionConeIso`), so the cone of complexes is a
limit cone degreewise and hence a limit cone. The terms of the reduction tower
of `K` are the reductions of the terms of `K`, so they are finite; the Library
theorem `isIso_limit_post_homology_of_finite_terms`
(`Langlands.Cohomology.InverseLimit.FiniteTermHomology`) then says that
homology commutes with the limit of the tower, and the limit of the tower is
`K`.
