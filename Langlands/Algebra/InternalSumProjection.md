# Projections of an internal direct sum of submodules

Standard linear algebra for an internal direct sum `M = ⨁ i, N i` of submodules of a module `M`
over a ring `R` (`DirectSum.IsInternal N`), in the namespace `Langlands.InternalSum`.

## The projections

`projection h i : M →ₗ[R] M` is the projection of `M` onto `N i` along the other summands: the
inverse of the isomorphism `⨁ i, N i ≃ M` given by `h`, followed by the `i`-th component and the
inclusion of `N i`. The basic facts are:

* `projection_mem`: its values lie in `N i`;
* `projection_of_mem`, `projection_of_mem_ne`: it is the identity on `N i` and zero on `N j`
  for `j ≠ i`;
* `projection_finsupp_sum`: on a finite sum `∑ m i` with `m i ∈ N i` it returns `m j`;
* `exists_finset_sum_projection`: every `x` is the sum of its projections `projection h i x`
  over some finite set of indices.

Each is proved from Mathlib's `DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem` and
`..._of_mem_ne`, and from `Submodule.mem_iSup_iff_exists_finsupp` applied to
`iSup N = ⊤`.

## Endomorphisms preserving the summands

`projection_comm`: if an endomorphism `T` of `M` maps each `N j` into itself, then
`projection h i (T x) = T (projection h i x)`. The proof writes `x` as a finite sum of elements
`m j ∈ N j`; then `T x` is the finite sum of the `T (m j) ∈ N j`, and both sides equal `T (m i)`
by `projection_finsupp_sum`.

`eq_iSup_inf_of_map_projection_le`: a submodule `X` mapped into itself by every projection is
the sum `⨆ i, X ⊓ N i` of its intersections with the summands, since each `x ∈ X` is the sum of
its projections, which lie in `X ⊓ N i`.

## Dimensions

Over a division ring `K`, with `M` finite-dimensional:

* `finrank_biSup_eq_sum`: for an independent family `N` (`iSupIndep N`) and a finite set `s`,
  `dim (⨆ i ∈ s, N i) = ∑ i ∈ s, dim N i`, by induction on `s` using
  `Submodule.finrank_sup_add_finrank_inf_eq` and the disjointness of `N a` from the sum of
  the others;
* `finrank_eq_sum_inf`: if `X` is mapped into itself by every projection and the summands
  vanish outside the finite set `s`, then `dim X = ∑ i ∈ s, dim (X ⊓ N i)`. The family
  `X ⊓ N i` is independent because the `N i` are, and `X` is its sum over `s` by
  `eq_iSup_inf_of_map_projection_le`.

## Use

`Langlands.Correspondence.Laumon.SwanOneTensorReduction` applies these results to the slope
decompositions of a representation and of its twist by a character, whose projections are
intertwiners.

The module imports only Mathlib (`Mathlib.Algebra.DirectSum.Module` and
`Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`). Its declarations depend at most on
`propext`, `Classical.choice` and `Quot.sound`.
