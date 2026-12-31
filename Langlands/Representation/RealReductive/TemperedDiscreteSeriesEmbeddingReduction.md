# The tempered embedding from coefficient asymptotics and discrete series

`temperedDiscreteSeriesEmbeddingReduction` derives the Hilbert-space
form of Langlands, §4, Lemma 4.10 under a choice of inputs for each
inner-type group. One may use the discrete-series existence criterion
directly, or use cuspidality of discrete coefficients together with
vanishing of cusp forms in the absence of compact Cartans on its
norm-one group. The conclusion is the full
`TemperedDiscreteSeriesEmbeddingStatement`.

The proof applies `coefficientAsymptotics` to find the common maximal
neutral face of the minimal chamber expansions of the tempered
representation. Extraction at the highest
neutral degree gives a nonzero linear map of its Harish-Chandra space
into continuous functions on the zero Levi. Compact relations and
Lie derivatives give parabolic covariance for the opposite parabolic.
The transverse chamber estimates and the infinitesimal character give
the square-integrable construction in `DiscreteSeriesFromFaceCoefficient`.
For the cusp-form inputs, the proof takes a single nonzero value of
the map, regarded as a smooth function. It verifies the cofinite central
equations, the left compact relations and square integrability for that
function. `zeroLeviVanishingCriterion` then gives the discrete-series
criterion on this particular zero Levi.
The resulting irreducible discrete-series constituent of the zero Levi
gives the isometric embedding into normalized induction. The
discrete-series existence criterion supplies cuspidality.

The stronger form `temperedDiscreteSeriesEmbeddingAt` keeps the initial
minimal pair fixed and assumes inner type directly. It records that the
chosen parabolic is opposite to a standard face of this pair. Choosing
any minimal pair and applying `connectedRealPointsInnerType` gives the
reduction above.
