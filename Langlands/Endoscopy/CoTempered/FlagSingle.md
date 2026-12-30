# The standard integral for the outer reflection

In the comparison of normalizations in AGIKMS, Theorem 6.5.1, the
maximal intertwiner depends on a single moving complex variable.
`Wing.single` constructs the continued family from one ordered edge,
using the algebraic lift of `FlagOuter`. The supplied edge includes
block and character data for the two positions, a positive compact
orbit mass and a regular-function fraction for the multiplier.

`outerLabel` retains the sign of each moving wing and sets the
residual positions to zero. At length one there is no internal shift.
The edge therefore uses the two opposite orders of the three wings.
Admissibility and finite length pull back from the algebraic Levi's
rational points. `ofEdge` uses the integral of this edge, its quotient
mass theorem and equality of the reflected norm chart with the
translated chart. The inducing vector map is the identity. The
`scalar` theorem recovers exactly the numerator divided by the
denominator from the supplied edge.

For the general one-variable argument, `Series.Single.initial` uses
surjectivity of the parameter line to pull a neighborhood in the
original chamber back to a neighborhood on the line. Thus the
continued operator has a denominator nonzero somewhere on this line,
and `cleared` gives the corresponding entire compact coefficients.
`regular` additionally assumes the continued denominator is nonzero
at the marked point. In the initial chamber `eval` gives the Weyl
integral formula at every group element with the same quotient mass.
The proof transports the integral along equality of lifts and applies
the inducing vector identity. Changing the target norm chart preserves
this formula and any specified scalar function on the initial region.

Identification of the fraction with the required local factors and
specialization of the maximal operator at a possible denominator zero
are separate questions.
