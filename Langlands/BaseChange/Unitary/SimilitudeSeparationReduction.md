# Reduction of the spherical weight separation

This module reduces `PrincipalSeries.SphericalWeightSeparation` (Labesse 1990, Proposition 8,
pp. 525–526) for an arbitrary `PrincipalSeries.BorelData` to four inputs, by counting Jacquet
weights. It works for any nonarchimedean, locally compact topological group with the Borel data
of [SimilitudePrincipalSeries](SimilitudePrincipalSeries.md); nothing specific to similitude
groups is used.

## Linear independence of characters

`Langlands.card_filter_eq_add_of_sum_eq`: let `ψ : ι → G →* ℂ` be a family of complex
characters of a monoid and `A`, `B`, `C` finite index sets with
`∑_{i ∈ A} ψ i g = ∑_{i ∈ B} ψ i g + ∑_{i ∈ C} ψ i g` for every `g`. Then every character `η`
occurs in `A` as often as in `B` and `C` together. Grouping each sum by the values of `ψ` gives a
vanishing linear combination of distinct characters, whose coefficients are zero by Dedekind's
independence of characters (`linearIndependent_monoidHom` in Mathlib).

## Additivity of Jacquet traces

`BorelData.jacquetMap` is the Jacquet functor of the Borel datum on an intertwiner (the map
`Jacquet.Localization.map` on unipotent coinvariants). `BorelData.trace_jacquet_eq_add`: for a
short exact sequence `0 → V → I → Q → 0` of smooth representations with injective `f`,
surjective `p` and `range f = ker p`, and a finite-dimensional Jacquet module of `I`, the trace
of every torus element on the Jacquet module of `I` is the sum of its traces on those of `V` and
`Q`. The Jacquet maps form a short exact sequence again: injectivity uses that the unipotent
radical is a union of compact subgroups (`Jacquet.Localization.map_injective_of_smooth`),
surjectivity and exactness in the middle are `Jacquet.Localization.map_surjective` and
`Jacquet.Localization.map_range_eq_ker`. The trace is then additive on the invariant subspace
and the quotient (`LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ`), and the
two pieces are identified with the Jacquet modules of `V` and `Q` by conjugating with the
linear equivalences given by the Jacquet maps.

## Finiteness

`BorelData.finiteDimensional_jacquet_of_hasWeylWeights`: a Jacquet module with Weyl-labelled
weights (`BorelData.HasWeylWeights`) is finite-dimensional, since its filtration has
one-dimensional graded pieces. `BorelData.finite_W_of_jacquetStatement`: if the full principal
series of one character has a Jacquet filtration labelled by all of `W` (`B.JacquetStatement`),
then the relative Weyl group `W` is finite.

## The separation

`BorelData.SphericalLabelsContainAbsoluteStabilizer R` is the multiplicity statement inside the
proof of Labesse's Proposition 8: for every unramified `χ` in Labesse's negative chamber
(`RootData.IsAntidominant`), every spherical constituent `V` that is a subrepresentation of the
principal series `I(χ)` has a Jacquet labelling, a finite set of Weyl elements, that contains
the stabilizer of the absolute value of `χ` (`UnramifiedCharacter.absoluteStabilizer`). In
Labesse's argument this comes from Frobenius reciprocity for the standard parabolic whose Levi
`M` is that of the absolute value of `χ`: the spherical subrepresentation maps onto the
irreducible unitary induction in `M` twisted by the absolute value, whose Jacquet module carries
all Weyl labels of `M`.

`BorelData.sphericalWeightSeparation_of R hJac hU hsub hfull : SphericalWeightSeparation R`
assumes

- `hJac : B.JacquetStatement`, the Jacquet filtration of every principal series labelled by all
  of `W`;
- `hU`, that the unipotent radical is a union of compact subgroups
  (`Jacquet.Localization.IsLimitOfCompactSubgroups`);
- `hsub : B.SphericalSubrepresentationStatement R`, the unique spherical constituent, which is a
  subrepresentation in the negative chamber;
- `hfull : B.SphericalLabelsContainAbsoluteStabilizer R`.

Proof. Fix `χ` in the negative chamber and let `V ⊆ I(χ)` be its spherical subrepresentation,
with labels containing the absolute stabilizer, hence the stabilizer of `χ`. Let `Q` be the
quotient of `I(χ)` by the image of `V`; it has a labelling `S_Q` by
`BorelData.hasWeylWeights_of_isSubquotient`. The traces on the three Jacquet modules are sums of
the labelled characters `δ^{1/2} χ^w` (`BorelData.trace_jacquet_eq_sum`), and they add up along
the sequence. By the independence of characters, the character `δ^{1/2} χ` occurs among all of
`W` as often as among the labels of `V` and `S_Q` together. Its occurrences in `W` are the
stabilizer of `χ`, all of which are labels of `V`; so no label of `Q` fixes `χ`.

Let `V'` be an irreducible subquotient of `I(χ)` not isomorphic to `V`. By
`SmoothRep.irreducibleSubquotient_dichotomy` it is a subquotient of the image of `V` or of `Q`.
The image of `V` is isomorphic to `V`, which is irreducible, so the first case would make `V'`
isomorphic to `V` (`SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible`). Hence `V'` is a
subquotient of `Q` and has a labelling contained in `S_Q`. Any other labelling `S` of `V'` gives
the same trace, so by the independence of characters `δ^{1/2} χ` occurs in `S` as often as in
the labelling inside `S_Q`, that is never: no label in `S` fixes `χ`.

## Source

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*,
Duke Math. J. 61 (1990), Proposition 8 and its proof, pp. 525–526.
