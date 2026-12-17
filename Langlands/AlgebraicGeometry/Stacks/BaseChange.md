# Scheme base change for algebraic stacks

For `s : S' ⟶ S`, `baseChange F s` reindexes `F` along `Over.map s`.
A point `ξ` over `U` gives `baseChangePoint F s ξ` over `U ×[S] S'`
by restriction along the counit of the adjunction between composition
with `s` and pullback along `s`.

The comparison `baseChangePointFiberIso` is an isomorphism of presheaves
on all schemes over the underlying scheme of the test object `T` over `S'`.
It compares the fibre of the new chart with the fibre of the original
chart evaluated at the same point over `Over.map s` of `T`. The proof
uses `PseudofunctorPointFiberReindex.adjPresheafIso` and identifies the
two iterated slices. This generalizes the use of that adjunction for
line bundles in `Picard.StackAtlasBaseChange`.

For the diagonal, the two morphism presheaves agree on objects after
reindexing. `StackPullback.pullHom_reindex` identifies the restrictions,
including the pseudofunctor composition isomorphisms. Passing to the
underlying scheme gives `baseChangeDiagonalIso`. Thus both scheme and
algebraic space models of the diagonal transport to the new base. The
chart comparison transports `IsPresentation` and `HasAtlas` for any `P`,
since the algebraic space model and its map to the test scheme stay fixed.

Finally `Over.map s` preserves covers for the slice fppf topologies. It
preserves pullbacks because both forgetful functors preserve connected
limits and the forgetful functor on the target reflects them. The descent
result `StackPullback.isStack_reindex` now gives the stack condition.
Together these comparisons prove `IsArtinStack.baseChange` and
`IsDeligneMumford.baseChange` for every `s`.
