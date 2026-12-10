# Limit-of-discrete-series data on an elliptic Cartan

`limitOfDiscreteSeriesCartanData` proves `LimitOfDiscreteSeriesCartanDataStatement`,
the limit-of-discrete-series input for the alternating Weyl expansion. The
Harish-Chandra data of a limit are those in Knapp, *Representation Theory of
Semisimple Groups* (1986), §XII.7, especially Theorem 12.26.

Connectedness of `⁰G` makes a nonzero summand in the nondegenerate limit
decomposition span the entire irreducible representation. The restriction
therefore has limit data on a compact Cartan of the identity component.
The intersection `𝔥 ∩ ⁰𝔤` is a compact Cartan by ellipticity of `𝔥`, and the
identity component has the same Lie algebra and involution as `⁰G`.
Compact Cartan conjugacy and conjugation of the limit data place the parameter
and positive system on this intersection.

A regular element \(X_0\) defining the transported positive system selects the
ambient roots with positive imaginary evaluation on its image in `𝔥`. Every
ambient root restricts to a root of the compact Cartan, so its value there is
purely imaginary and nonzero. Filtering the given finite set of roots and
their negatives by that sign gives a positive system. The sign changes under
negation and is additive, giving disjointness and closure under root sums.
Each compact Cartan root extends along the projection with kernel the split
central summand. The projection is a left inverse to the inclusion, so this
extension has the same evaluation on \(X_0\). These restriction and extension
maps give the equivalence of positive-root membership in the statement.
