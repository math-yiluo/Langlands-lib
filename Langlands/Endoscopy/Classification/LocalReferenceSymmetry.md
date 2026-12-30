# Projected classes and invariant orbital values

This is a sufficient criterion for the reference tests in the comparison
of co-tempered and tempered packets in AGIKMS, arXiv:2410.13504v3, §5.4,
Theorem 5.4.1 (pp. 102–103). It combines the projection criterion of
`LocalReferenceCharts` with finite group averaging and the product
argument of `LocalReferenceProducts`.

## Restriction maps

At the chosen datum, assume there are no irrelevant restrictions.
Require that every automorphism of a relevant lower coordinate acts on
the restriction map by precomposition with an automorphism at the top.
When two lower coordinates have the same label, also require that their
restriction maps agree up to such precomposition, with the codomains
identified along the equality of labels.

On a fixed class at the top these two assumptions give lower fixedness
and consistency at repeated labels. There is no vanishing condition left.
Thus `projected_eq_fixed` identifies the projected image with the top
fixed subspace whenever the chart has `LocalProjection`.

## Reading orbital values

On a principal chart suppose the top group of automorphisms is finite
and each indicated orbital functional is invariant. Averaging a class
gives a fixed class with the same readings by `GeometricTransfer.average_fixed`
and `GeometricTransfer.dual_average_eq`. Hence it is possible to realize
the readings by a principal match. The original class itself need not
be in the projected image.

For an ordered chart apply this argument to the two principal factors
separately. A fixed ambient class whose values factor belongs to
`ProductClasses`. When the top action on the ambient quotient is trivial,
it suffices to factor the values on all pure tensors. When the only
possible nonidentity action interchanges the inputs of the test map,
the squares are fixed, and only their values need to factor. In both
cases the test map must have range containing the projected image.
The resulting `ProductTests` imply generation by the tensor expansion
and polarization argument in `generated_of_productTests`.

The restriction symmetries, invariance of the readings and properties
of the product map are hypotheses on the particular charts. The
criterion makes no claim that every endoscopic datum satisfies them.
