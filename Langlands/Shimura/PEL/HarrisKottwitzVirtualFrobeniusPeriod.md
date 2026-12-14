# The integral image of virtual Frobenius

`VirtualDieudonne.virtualPull` acts on the integral Dieudonné module of the
abelian tower via the prime-local tower functor. Given a finite realization
compatible with Frobenius, `virtualPull_range` identifies its image with
that of `F^n` for every positive period `n` and any prime-local twist
isomorphism.

The proof factors relative Frobenius at period `n+1` through the relative
Frobenius at period `n` and the single step on the base change. To verify
the factorization we compare projections to the original scheme under the
base change composition isomorphism. Naturality and the addition law for
absolute Frobenius give the required equality.

Pullback reverses composition. The single step contributes the image of
`F`, which passes through the preceding pullback since the latter intertwines
Frobenius. Induction now gives the image of `F^n`. Both the composition
isomorphism and the prime-local twist act by tower isomorphisms, so neither
changes the image.
