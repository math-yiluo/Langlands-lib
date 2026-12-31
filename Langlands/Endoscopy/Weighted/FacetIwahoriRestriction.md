# Realizing linear Weyl actions on the split torus

`Chart.exists_normalizer_of_linearWeyl` realizes an element \(w\) of
`t.linearWeyl` by a rational point \(n\) normalizing the maximal split torus
\(T\). For every absolute character \(\chi\), restriction to \(T\) takes
\(w\chi\) to the Weyl action of \(n\) on the restriction of \(\chi\).
`Chart.exists_linearWeyl_of_normalizer` gives the converse existence statement.
Both use the chart realization of the transport and the containment of \(T\)
in the geometric chart torus.

The proof uses the character and cocharacter descriptions of the split
apartment in `FacetSplitFlat` and `FacetIwahoriDirections`. Write \(j\) for
the inclusion of \(T\) into the chart torus after base change to the separable
closure. A geometric automorphism \(\phi\) of the chart torus preserves this
subtorus if both \(\phi\) and its inverse take every cocharacter of \(T\)
into \(T\). Indeed, one assembles the factorizations of the coordinate
cocharacters using the sum of the coordinate projections and inclusions
of a split torus. Cancellation against \(j\) shows the two resulting
endomorphisms are inverse.

For a cocharacter of \(T\), the integral pairing with restricted characters
gives an invariant functional. Precomposing it with \(w\) or \(w^{-1}\)
keeps it invariant, by the rational direction condition in `linearWeyl`.
The apartment description supplies a split cocharacter with precisely this
new pairing. Perfectness of the geometric lattice pairing then gives the
required factorization on cocharacters.

`FacetSplitAutomorphism` supplies a geometric normalizer representative
of the absolute Weyl element. Conjugating into chart coordinates and applying
the factorization gives an action on the geometric split subtorus. The
rational lifting result in `RelativeWeylAbsoluteRestrictionProof` realizes
this action over the ground field. Pullback along the inverse automorphism
gives the asserted equality on characters.

Conversely, `Chart.exists_leviWeyl_restrict` gives an absolute Weyl
representative for a rational normalizer. Equality of restricted characters
is detected by all rational directions. Applying this criterion to a character
and its tame transforms, after transport by the representative or its inverse,
proves the two implications required by `linearWeyl`.
