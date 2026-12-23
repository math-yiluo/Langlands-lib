# Signed Casimir bounds for the canonical discrete spectrum

`AdelicTwist.HasCartanCasimir` compares the signed sum of squares
of a frame with the invariant forms used to evaluate infinitesimal
characters. For each split Cartan and basis of cocharacter directions
allowed by `AdelicTwist.IsSpectralNormPair`, the signed sum must be a
Casimir whose inverse Cartan quadratic form is real and nonnegative
on real covectors in those coordinates. This is an additional geometric
condition on the frame. `AdaptedFrame` gives centrality of the sum.

`AdelicSpectralNorms.signedValue_bound` chooses the common Cartan,
basis and change of coordinates from the norm pair. For every character
it takes a parameter provided by the same norm pair. Its imaginary size
then agrees with the coordinate size used in `CartanCasimir.lower_bound`.
Equality of the central elements identifies the resulting scalar with
`AdaptedFrame.signedValue`. Thus the lower bound is uniform over all
characters of a fixed imaginary size.

`HeckeDiscrete.SpectralFrame` combines this compatibility for an adapted
frame at the initial level with `CommonNorms` across levels and
`CanonicalHalfMass` for the frame projected to norm one. The latter is
the localization hypothesis of `HeightConcentration`. The compactness
of the archimedean subgroup in the Hecke data allows
`AdaptedFrame.canonicalSpectrum` to construct the counted spectrum.
`SpectralFrame.spectralBound` applies `hasSpectralBound_of_radius`
to that spectrum, using its projection identity `canonicalSpectrum_X`
and the uniform scalar bound. This works for any map on the Hecke
families and any single test function bound.
