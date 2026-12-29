# Admissible traces at a height modulo torsion

In Arthur, *A stable trace formula III*, §5, Lemma 5.1 (pp. 63–70),
central translation on a fixed component enters the reduction to finitely
many orbital forms. This module derives the compact central action for
virtual admissible characters on a component supported at one height
modulo torsion. The finite Fourier series condition is inspired by the
Paley–Wiener argument on pp. 67–68.

`sourceFreeTransform` evaluates a distribution family on the sum of the
representative slices of a test in `sourceFreeComponent`. Assume each
outside distribution and each distribution sampled on the parameter
group belongs to a `sourceCharacterSpan` with a scalar function that
may depend on the distribution. `fullSourceRow_pull` sums the common
pullback scalar over all height classes for a single distribution.
Consequently central pullback by a kernel element preserves the outside
vanishing conditions. It also preserves support since it does not
change height. This gives `sourceFreeComponent_pull`.

For a fixed kernel element the pullback is periodic on each test. If
the sampled transform of each component test is a finite character sum
on a connected topological group, `Torus.common_scalar_on_submodule`
restricts the periodic action to the component and applies
`Torus.common_scalar_of_periodic`. Thus `sourceFreeTransform_scalar`
gives a scalar working simultaneously at all sample points. With Fourier
densities at one representative of each realized central class above the
given free height, `sourceFreeExpansion_of_distributions` now supplies
`SourceFreeExpansion`.
