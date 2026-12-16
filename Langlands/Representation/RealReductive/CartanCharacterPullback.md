# Cartan characters under a real Lie equivalence

Let \(e\) be a real Lie algebra equivalence between the Lie algebras of two
real reductive groups realized in the same ambient algebra. Suppose \(f\)
is its restriction to an equivalence of real Cartans. For a real-linear
complex-valued form \(l\) on the target Cartan,
`cartanSliceParameterCharacter_comp_lieEquiv` identifies the central character
of \(l\circ f\) with the character of \(l\) precomposed with the induced map
of enveloping centers.

The proof extends the equivalences to the complexifications. Writing each
Cartan element as a real part plus \(i\) times a real part shows that the
complexified equivalence maps the first complex Cartan onto the second.
`complexCartan_ext` checks the equality of complexified linear forms on real
generators. The result follows by `cartanSliceParameterCharacter_eq_complex`
and naturality of the highest-weight parameter character from
`InnerCartanTransport`.

For an inner-type group `RepresentsCartanCharacter.conj` uses
`innerTypeEnvelopingCenter` to remove the center map for conjugation. For
the Lie equivalence with the identity component, `componentCharacterPullback`
retains the map of centers. `representsCartanCharacter_identityComponent`
computes the corresponding pullback using `identityComponentCartanEquiv`.
