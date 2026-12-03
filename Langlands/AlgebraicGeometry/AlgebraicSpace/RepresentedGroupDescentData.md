# Čech descent data from a represented group presheaf

Suppose a presheaf of groups on schemes over `B` has underlying presheaf
represented by `P` after restriction along `p : S ⟶ B`.
`RepresentedGroupDescent.groupScheme` puts the group-object operations on
`P` using Yoneda. The point comparison from the induced group scheme
identifies points after any further base change with the original sections
on the test scheme viewed over `B`. This comparison is multiplicative.

For two base maps with equal composites to `B`, the comparisons have the
same target group. Their composite gives an isomorphism of point functors,
and the fully faithful group-valued Yoneda functor gives the group-scheme
isomorphism. On a triple overlap, each of the three pulled-back
isomorphisms preserves the comparison with the same original point.
The cocycle follows by injectivity of that comparison and the formula
for projection under iterated scheme pullbacks. `datum` is the resulting
actual Čech datum.

The construction is the represented point-functor form of the Čech
descent definition of Milne, *Algebraic Groups* (2017), Appendix A.81,
printed p. 585, PDF p. 601. The retained source is
`milne-2017-algebraic-groups` with SHA-256
`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
