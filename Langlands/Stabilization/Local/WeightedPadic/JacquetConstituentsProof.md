# Passing from ordinary constituents to twisted Jacquet traces

`constituentReduction` proves `ConstituentReduction` from [JacquetConstituents](JacquetConstituents.md). The ordinary spectral assertions remain hypotheses. The argument combines finite-length dévissage, normalization of intertwining operators and the comparison of two realizations of a Jacquet module.

## Dévissage with both twists

The proof adapts the socle argument of [CharacterTwistDevissage](../../../BaseChange/TwistedCharacter/CharacterTwistDevissage.md) to a group automorphism $\theta$ and a character $\chi$ acting together. Suppose
\[
\rho(\theta g)T v=\chi(g)T\rho(g)v.
\]
Images of invariant subspaces are invariant by surjectivity of the automorphism. Preimages are invariant since the character never vanishes. Pulling a subrepresentation of the image back and intersecting with the source shows that each irreducible has zero or irreducible image. Thus $T$ preserves the socle even if it is singular.

For a quotient of the original finite-length representation, induct on the kernel of the quotient map in reverse inclusion order. The socle of each nonzero quotient is nonzero by the Artinian property, so removing it strictly enlarges the kernel. Admissibility passes to both terms. `twistedDistribution_shortExact` adds their traces. On the semisimple socle use `exists_irreducible_diagonal_resolution` and sum diagonal traces. Each diagonal block satisfies the same intertwining identity, since its inclusion and projection are equivariant. Each summand embeds in a quotient of the original representation and hence is an ordinary subquotient. This gives `Constituents.devissage` for membership in any subspace of distributions containing the required irreducible traces.

## The two kinds of irreducible blocks

A central scalar $c$ gives an eigenvector equation for the dual of left translation of tests by `twistedDistribution_leftTranslate_of_smul`. This suffices for the generalized eigenspace used by `centralSpectrum`.

For a normalized-exponent tempered irreducible, `temperedIrreducibleUnitarizable` supplies the invariant form, and `normalizedExponentAnalyticTempered` verifies analytic temperedness. View the block as an intertwiner between the character twist and the pullback by the automorphism. Both are irreducible. A zero block contributes zero. For a bijective block the form normalization from [InductionGenerationSpan](InductionGenerationSpan.md) rescales it by a nonzero scalar to an isometry. The rescaled pair is a `TemperedOmega`, so linearity gives the original trace in the tempered span.

## Comparing the actions

`sourceJacquetAction` constructs the operator at the Levi origin on actual radical coinvariants. In `Constituents.identify` pull back `normalizedJacquetOrdinaryEquiv` to rational Levi points. The inverse half character is the ratio of the chart root at the identity to its value at the acting element, by the half-character calculation in [GradedMackeyModel](GradedMackeyModel.md). This gives precisely the action supplied by `sourceJacquetAction`, since the images of vectors in the coinvariants exhaust that space. Thus the representation on which the trace is taken is a quotient, in fact an isomorphic copy, of the ordinary normalized Jacquet module. Apply dévissage to this quotient on both sides with the same central element as in `OrdinaryExponents`.
