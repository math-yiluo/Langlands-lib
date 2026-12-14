# Finiteness of irreducibles at a fixed infinitesimal character

The finite-cover argument implements the last step in Wallach (1988), Theorem 5.5.6,
pp. 155–156. Each irreducible at the specified character occurs among the composition
factors of one of finitely many finite-length modules. The irreducibles being counted
can have carriers in a different universe from the covering modules.

`infinitesimalCharacterFiniteness_of_finite_length_cover` chooses a composition series
for each covering module. The constituent compression lemma realizes each irreducible
as a constituent of a successive quotient, hence as isomorphic to that quotient.
For each pair of successive indices realized by at least one irreducible, the proof
chooses one such irreducible in the prescribed universe. Composing the isomorphisms
with the common quotient shows that every irreducible is isomorphic to one in this
finite list.

An injective intertwiner realizes its source as a constituent of its target
by inverting the induced equivalence onto the stable range. If both actions of
the centre are scalar, intertwining the enveloping actions on a nonzero vector
shows that their characters agree. An equivariant inclusion of smooth compact-finite
vectors into a representation of finite compact multiplicities also gives finite
compact multiplicities on the smooth compact-finite vectors. Principal-series
modules for equivalent inducing representations at the same exponent are equivalent
by `ParabolicPair.exists_normalizedInduction_equiv` and
`isEquivalent_harishChandraModule`.

The scalar-action argument uses the inner type of the full Levi from
`langlandsDecomposition` and transports it to the zero Levi. The compact
zero Levi has a θ-stable Cartan, and its finite-dimensional inducing representation
has a parameter on the complexified Cartan. `inducedInfinitesimalCharacter`
then supplies scalar action on the Fréchet representation of
`ParabolicPair.normalizedInduction`, which is definitionally the representation in
`MinimalPrincipalSeriesData`. The derivative condition determines the Lie action
on its Harish-Chandra space, so the scalar character applies to each choice of
Harish-Chandra module actions. The induction formula is Wallach (1988),
§§3.5.7–3.5.8, pp. 89–90.

For the principal-series cover, `minimalPrincipalSeriesParameterFiniteness`
provides a finite list of parameters up to equivalence. Choose a Harish-Chandra
module for each member. Each has finite length by admissibility and
`minimalPrincipalSeriesFiniteGeneration`. Compact admissibility follows from
`ParabolicPair.isAdmissibleLC_normalizedInductionRep` for the
finite-dimensional inducing representations.
`algebraicMinimalPrincipalSeriesSubrepresentation` embeds
any irreducible into a principal series, and character comparison puts those
inducing data in the finite list up to equivalence. Composing the embedding
with the equivalence realizes the irreducible as a constituent of a member of
the cover. This uses the subrepresentation argument of Wallach (1988),
§3.8, pp. 97–100.

The assembly chooses a minimal pair for each real reductive group and uses
inducing coefficients in universe zero. The finite-cover result yields the
finiteness statement in the arbitrary universe of the irreducibles being
classified.

To pass from admissibility and finite generation to finite length,
`infinitesimalCharacterFiniteness` applies
`finitelyGeneratedAdmissibleGKFiniteLengthReduction` in the universe of the
induced modules. This uses a minimal parabolic pair, Casselman's nilradical
quotient theorem, Osborne finite generation, and exactness and finite length
of the Jacquet module. The last input follows from
`jacquetModuleFiniteLengthReduction` using the same quotient theorem,
the split Cartan theorem, the Harish-Chandra isomorphism, finiteness of the
root reflection group and separation of its orbits by invariant polynomials.
These two reductions follow Wallach (1988), Theorem 4.2.1, p. 112 and
Lemmas 4.1.3–4.1.4, pp. 109–111, respectively.
