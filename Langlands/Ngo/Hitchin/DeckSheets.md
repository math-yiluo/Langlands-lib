# Translating a sheet of the split cover

`MarkedModification.deckSheet` associates to a lift $l$ through a cover
$p$ and a group element $g$ the graph of $g^{-1}l$ on the base change.
The inverse implements the left action on functions by precomposition.
The two projections identify this section, give the identity sheet at
$g=1$ and show compatibility with changes of test scheme.

`deckSheet_disjoint` assumes freeness on geometric points along the lift.
An intersection of the two images yields a point of the fibre product of
the sections. Passing to the algebraic closure of its residue field and
projecting to the test gives the same geometric point on both sides.
Projecting to the covering scheme then gives a fixed geometric point for
$g^{-1}$, forcing $g=1$.

For a subgroup acting compatibly over the split cameral cover,
`split_deck_free` deduces freeness from simple transitivity on the regular
open using `MarkedSplitCameralProof.split_torsor`. A regular torus frame
ensures that the test lies in this open, yielding
`split_deckSheet_disjoint`. These are auxiliary geometric steps in the
induced torus calculation of Ngô, *Fibration de Hitchin et endoscopie*,
Lemma 6.6, pp. 30–32, as used for the marked formula in *Le lemme
fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73.
