# Jacquet’s theorem for normalized products of discrete series

`Langlands.Classification.localFieldSquareIntegrableProductTempered` proves
`LocalFieldSquareIntegrableProductTemperedStatement`. For every block shape over a
nonarchimedean local field, the normalized product of irreducible square-integrable
factors is irreducible and tempered modulo the centre for every Haar measure on the
central quotient. See Kudla, *The local Langlands correspondence: the non-archimedean
case*, Proposition 2.2.1 and the discussion that follows it.

The proof applies `localFieldSquareIntegrableProductTemperedReduction` to three
general results. For the first, `AllFieldBZ.segmentHeadSquareIntegrableReduction`
combines `inductionEndpointCriterion` with `orderedSpecialEmbedding`. The first
clause of the resulting classification identifies each factor with a segment
head, taking the twist to be zero. The
reduction uses unitarity of the central characters to rule out linkage. Indeed,
on a common integral twist line the central character identities force the two
segments to have the same midpoint. One then contains the other. In positive
rank `AllFieldBZ.Classification.unlinkedSegmentHeadProductIrreducible` gives
irreducibility in the given block order.

For temperedness the reduction first applies
`isTemperedModCenter_of_squareIntegrable` to each factor. In positive rank
`temperedProductReduction` applies `glTemperedExponentCriterion` to pass from
temperedness of the factors to weak Jacquet bounds, transfer those bounds to
the normalized product, and deduce its temperedness. We specialize this argument
to the field with its given topology. Only the temperedness part of each factor
hypothesis is needed for this step. The reduction treats rank zero
separately. The empty product is one-dimensional and the central quotient is a
singleton, so each coefficient norm belongs to every required $L^{2+\varepsilon}$
space.
