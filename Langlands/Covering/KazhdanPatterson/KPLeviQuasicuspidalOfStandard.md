# Refinement quasicuspidality from standard cuspidality

The module `KPStandardLeviCuspidality` proves that quasicuspidality of a
representation of a covered block Levi, tested by refinements of its block
shape (`IsKPLeviQuasicuspidal`), implies standard cuspidality of its transport
to the covered standard Levi of the matching root subset
(`IsKPStandardCuspidal`, the vanishing of the Jacquet modules along all proper
root subsets). This module proves the converse, so the two notions agree.

## Setting

Let `F` be a nonarchimedean local field, `σ` a cocycle of `GL_r(F)` with values
in the `n`-th roots of unity, `D` local splitting data for its projection (which
gives the topology on the cover) and `hn : (n : F) ≠ 0`. For a root subset `I`
of the `r - 1` simple roots, `kpRootShape r I` is its block shape and
`kpStandardLevi σ I` the covered standard Levi.

## Statements

- `kpLeviRefinementRoots S`: for a refinement `S` of the block shape
  `kpRootShape r I`, the root subset of the flattened shape
  `(kpRootShape r I).flatten S`.
- `kpRootShape_kpLeviRefinementRoots`: the block shape of
  `kpLeviRefinementRoots S` is the flattened shape.
- `kpLeviRefinementRoots_subset`: `kpLeviRefinementRoots S ⊆ I`.
- `kpLeviRefinementOfSubset_kpLeviRefinementRoots`: the refinement attached by
  `kpLeviRefinementOfSubset` to `kpLeviRefinementRoots S` is `S` again. Together
  with `flatten_kpLeviRefinementOfSubset` this makes the two constructions
  inverse to each other.
- `flatten_wholeRefinement`: flattening the refinement with one inner block per
  block of `B` gives `B`.
- `kpLeviRefinementRoots_ssubset`: if the refined parabolic of `S` is not the
  whole block Levi, then `kpLeviRefinementRoots S` is a proper subset of `I`.
- `isKPLeviQuasicuspidal_of_isKPStandardCuspidal`: a smooth representation `V`
  of `kpStandardLevi σ I` that is standard cuspidal is quasicuspidal for the
  block shape `kpRootShape r I`.
- `isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape`: for a block shape `B`
  with `kpRootShape r I = B` and a smooth representation `V` of the covered
  block Levi of `B`, standard cuspidality of the pullback of `V` along
  `kpShapeLeviEquiv` implies quasicuspidality of `V`.
- `isKPStandardCuspidal_shape_iff`: in the same situation the two conditions
  are equivalent; the reverse implication is `isKPStandardCuspidal_of_shape`.

## Proof

Passing to cuts reverses inclusion of root subsets (`kpRootShape_cuts`), and a
flattened refinement has all the cuts of the coarse shape
(`Aubert.cuts_subset_flatten`), so `kpLeviRefinementRoots S ⊆ I`. Both `S` and
the refinement attached to `kpLeviRefinementRoots S` flatten to the same shape,
so they are equal by `Aubert.flatten_refinement_injective`.

The flattening of the whole refinement has as many blocks as `B` and contains
the cuts of `B`. Equal cardinality of cuts gives equal cuts, hence the same
shape. If `kpLeviRefinementRoots S = I`, then `S` flattens to
`kpRootShape r I`, so `S` is the whole refinement and its refined parabolic is
the whole Levi (`Aubert.wholeRefinement_refinedParabolic_eq_top`). This gives
`kpLeviRefinementRoots_ssubset`.

For the main implication, let `S` be a refinement with proper refined parabolic
and `J = kpLeviRefinementRoots S ⊂ I`. Rewrite `S` as the refinement attached to
`J`. Its lifted refined radical is the lifted unipotent radical of `J`
restricted to `kpStandardLevi σ I`, the identity used in
`isKPStandardCuspidal_of_isKPLeviQuasicuspidal`. Standard cuspidality makes the
Jacquet module along `J` trivial. As a vector space this is the coinvariant
quotient by the localization relations for the trivial character, which equal
the ordinary coinvariant relations (`Jacquet.Localization.relations_one`). So
the coinvariants of `S` vanish. The shape version follows by substituting
`B = kpRootShape r I`.

## References

Kaplan, Lapid, Zou, *Classification of irreducible representations of
metaplectic covers of GL(r)*, Represent. Theory 27 (2023), §5.4 (Cuspidal
support, printed p. 1070): a representation of a covered Levi is cuspidal when all its proper
Jacquet modules are trivial. The two predicates compared here are two ways of
indexing the proper standard parabolic subgroups of a covered Levi: by
refinements of its block shape and by subsets of its roots.
