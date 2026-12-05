# Adjoint site comparisons along an étale object

`classicalSiteMapBaseChangeIso_mate` identifies the two comparisons of the
classical site functor with étale restriction. Postcomposition on each
site is left adjoint to base change. Under these adjunctions the mate of
the postcomposition comparison is the base-change comparison.

The proof uses the counit formula for adjunction mates. The counit is the
first projection of the pullback. `classicalSiteMapBaseChangeIsoOf_hom_fst`
identifies this projection with the complex point map of the algebraic
projection. The second projection is the structure
map of the local homeomorphism over the smaller complex point space. The
two maps therefore agree by the pullback universal property.
`classicalSiteMapBaseChangeIso_unit` gives the corresponding unit
identity at each étale object over the smaller scheme.
