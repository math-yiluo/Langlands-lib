# Rational presentations in rank zero

The ambient group is trivial. `zeroRankIntertwiner` takes the value of a
section at the identity, reindexes its tensor factors, and returns the
corresponding constant section. The action of the trivial group makes
this an intertwiner. There are no inversion coordinates, so the product
measure on the coordinate space has mass one, as does its quotient image.
Every scalar test of the integrand is constant, and integration gives the
value at the identity with the required reindexing.

`exists_unnormalizedPresentation_zero` uses denominator one and the constant
polynomial operator on the chart given by evaluation at the identity and
reindexing. The presentation gives the integral at every parameter.
