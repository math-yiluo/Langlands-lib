# The Hilbert subquotient theorem

The canonical Harish-Chandra module of the underlying Fréchet
representation is algebraically irreducible by
`isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule`. In inner type,
`irreducibleAdmissibleCharacters` makes the enveloping centre act by
scalars. Since the module is nonzero, the map from the scalars to its
endomorphisms is injective. Factoring the enveloping action on the
centre through the range of this map gives the specified algebra
character.

Choose a minimal parabolic pair by `minimalParabolicPairExistence`.
The theorem `algebraicMinimalPrincipalSeriesSubrepresentation` then
gives an injective intertwiner into the Harish-Chandra module of a
normalized principal series with finite-dimensional irreducible
unitary inducing type. This is the algebraic embedding step in the
approach of Wallach, *Real Reductive Groups I* (1988), §§4.2.2–4.2.3,
printed pp. 112–113. Clause (c) of `inductionBasicStatement` gives
admissibility of the induced representation at the chosen exponent.

The range of the injection is stable under both actions. The inverse
of `LinearEquiv.ofInjective` is a surjection from that range to the
original Harish-Chandra module. The two intertwining identities for
the injection give the two identities for its inverse on the range.
This supplies the stable subspace and surjective map required by
`SubquotientTheoremStatement`.
