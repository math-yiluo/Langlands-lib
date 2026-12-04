# The restriction sequence for a Cartier twist

For an ideal sheaf \(J\) and an invertible module \(L\),
`cartierTwistSequence` is the sequence \(0\to J\otimes L\to L\to
j_*j^*L\to0\), with the middle term expressed using the tensor unit
and the last term as a cokernel. Tensoring by the invertible module
preserves the ideal sequence. The projection formula identifies the
cokernel with the pushforward along the closed immersion \(j\). Since
\(j\) is affine, the cohomology of this pushforward agrees with that
of the restriction on the closed subscheme.

The long exact cohomology sequence makes first cohomology of the
ideal twist surject onto first cohomology of \(L\) when the restriction
has vanishing first cohomology. Restriction on global sections is
surjective if the map on first cohomology from the ideal twist to \(L\)
is injective. This includes the case where first cohomology of the
ideal twist vanishes. A lifted section generates \(L\) at each point
where the given section generates on the closed subscheme. In a local
frame, the coefficient of the lift maps to a unit on the subscheme
near that point, so its germ in the ambient local ring is a unit.
For an effective Cartier divisor, the ideal is invertible and cancels
one factor of its dual. This gives the induction on positive twists
used to lift a section in the Stacks Project, version ed88ff78,
*Resolution of Surfaces*, Lemma 16.8 (tag 0C2M, pp. 49–50).
[Lemma 16.8](https://stacks.math.columbia.edu/tag/0C2M)
