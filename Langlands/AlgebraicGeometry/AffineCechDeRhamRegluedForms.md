# Closed forms of a lifted summand on the reglued scheme

For the regluing constructed from `HodgeSummandCocycles`, suppose the
original closed forms are the vectors of the supplied differential
frame on every chart. On each new chart, `regluedFormCochain` uses the
inverse coordinate map to transport the corresponding representative's
form component. Naturality of the exterior derivative gives closedness.
On a pair intersection, apply the section map at the second vertex.
The transition formula and the total cocycle equation identify the
restrictions of the two forms. The section map is invertible there,
so they agree before pullback as well. These give `regluedClosedForm`.

If the reduced scheme is proper over the quotient base, the structure
morphism of the reglued scheme is smooth and proper. The corrected
pullback of the class of a `regluedClosedForm` then recovers its
chosen degree-one cocycle class. The local form component is pulled
back along the chart isomorphism. In the function component the original
zero cochain contributes zero. The difference of the second section
map and the first is the overlap derivation after the first section
map. Precomposition of the contraction gives the contraction of the
first chart's form component, which is the chosen overlap function.

On any tuple intersection, the pulled-back new vectors are congruent
to the original basis modulo the square-zero ideal. The square-zero
change of basis lemma gives a basis there. If the reglued scheme has
constant global functions, these bases and the compatible closed
forms give a spanning family for the first Hodge step. The computed
images are the chosen generators of the supplied summand, which proves
`map_hodgeF1_reglued`.

This is the affine calculation of the lifted filtration from the
corrected cochain formula and the square-zero transition maps.
