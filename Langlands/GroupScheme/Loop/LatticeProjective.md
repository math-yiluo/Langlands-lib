# Projective stages for GL lattices

`Langlands.GroupScheme.Loop.LatticeProjectiveStatement` asserts that over
any field $k$ the functor `lattices (CommRingCat.of k) r` has an
`IndSchemePresentation` by projective $k$-schemes. Its transition maps are
closed immersions. The injections from the affine points of the stages to
lattices are natural, compatible with transitions and jointly exhaustive.
For each $n$ and each commutative $k$-algebra $A$, the image of the $n$th
stage consists precisely of the lattices between $t^n A[[t]]^r$ and
$t^{-n} A[[t]]^r$.

This is a derived formulation of the projective stages for the GL model of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39. It specifies the stages by symmetric bounds and works
on all affine tests, including nonreduced rings. The motivation is to use
shift-stable submodules of the finite coefficient window with projective
quotient. The two extreme coordinate blocks control the inclusions between
successive stages. This file states the result and does not prove it.
