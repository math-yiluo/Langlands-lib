# Changing the structure group of a torsor

For an isomorphism $e:G\simeq H$ of group schemes over $S$,
`P.changeGroup e` keeps the $S$-scheme of a left $G$-torsor $P$. Its new
left action satisfies $h\cdot x=e^{-1}(h)\cdot x$ on every test scheme.
`changeGroupFunctor e` keeps each underlying equivariant isomorphism.

## Construction and verification

This is restriction of scalars for internal actions in `Over S`, using
Mathlib's `Mod.scalarRestriction` with the inverse of $e$. The shear
for the new action is the composite of $e^{-1}\times 1_P$ and the original
shear, as checked on both projections. Both maps are isomorphisms. The
flatness, local finite presentation and surjectivity conditions on the
structure map are unchanged.

`changeGroupTrans` compares two successive changes with transport along
the composite by the identity of the underlying scheme. The pointwise action
formula reduces compatibility to associativity of composition. For a change
along $e$ and back along $e^{-1}$, cancellation gives `changeGroupCancel`.
These identity maps are natural on arrows and give the unit and counit of
`changeGroupEquivalence e`. Its triangle identity holds on the underlying
isomorphisms.

For $b:T\to S$, `changeGroupPullbackIso e b` compares the functor that
changes group and then pulls back with the functor that pulls back and then
changes group along $b^*e$. Its components are identity maps on the pulled
back schemes. Equivariance follows from naturality of the monoidal
comparison of `Over.pullback b` in its first variable.
