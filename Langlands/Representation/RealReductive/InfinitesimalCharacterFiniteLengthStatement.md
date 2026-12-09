# Finiteness and finite length at a fixed infinitesimal character

`Langlands.RealReductive.InfinitesimalCharacterFiniteLengthStatement` is S2.4′
of the [real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
For `R.IsInnerType`, fix a complex algebra homomorphism `χ` from
`R.envelopingCenter` to `ℂ`. `HasSpecifiedInfinitesimalCharacter R dπ χ`
says that the enveloping extension of the Lie action sends each `z` in this
centre to the scalar endomorphism with scalar `χ z`.

The first conclusion gives a finite family of irreducible modules for
`(R.complexLieAlgebra, R.maximalCompact)` with the specified character.
Every irreducible module with that character admits a linear isomorphism
to a member of the family that intertwines both actions. This includes
the action of every component of the maximal compact subgroup.

The second conclusion treats any admissible module with that same
character. Both strict orders on `Langlands.Archimedean.GKStableSubspaces`,
ascending and descending, are well-founded. These are the chain
conditions used by `Langlands.Archimedean.gkCompositionSeries`. The
finite-length conclusion is derived from finiteness of the irreducible
classes: each nonzero subquotient of a chain has an irreducible subquotient
with character `χ`. Choose a compact type in each of the finitely many
irreducible classes. Exactness for compact types bounds the chain length
by the sum of the multiplicities of these types in the original module.

## Source

N. R. Wallach, *Real Reductive Groups I* (1988), Theorem 5.5.6, printed
p. 155, gives finiteness for characters of the `Ad(G)`-fixed algebra
`Z_G(𝔤)`. Section 3.4.1, printed p. 82, identifies that algebra with
the centre in inner type. Source ID `wallach-1988-real-reductive-groups-i`,
PDF SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
