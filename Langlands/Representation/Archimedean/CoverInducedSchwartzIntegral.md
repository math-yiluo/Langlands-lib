# Integrating Schwartz tests against normalized sections

The map `coverInducedSchwartzIntegral` integrates inverse left translates of
a normalized section against a scalar Schwartz test. It assumes polynomial
growth for each right derivative of the section in the algebraic scale.

Submultiplicativity of the scale gives a weighted integrable majorant on
every set of translate points with bounded scale. Continuity follows from
dominated convergence. Along each lifted right exponential curve the same
estimate bounds the next derivative on a compact real parameter interval.
Differentiation under the integral then gives the full right word identity
`iteratedRightDerivative_coverInducedSchwartzIntegral`.

The normalized transformation law passes through the integral because its
scalar factor and coefficient operator are independent of the integration
variable. Thus the resulting function belongs to the same smooth induced
section space as the input.
