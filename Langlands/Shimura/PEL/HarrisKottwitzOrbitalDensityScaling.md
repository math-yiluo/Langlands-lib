# The common trace-density scale in the Harris stable orbital formula

A positive rescaling of the centralizer Haar measure rescales its
quotient measure by the reciprocal. The subgroup average scales by
the same factor as the subgroup measure. In the Weil formula this
factor cancels the quotient factor, giving compatibility for the
same ambient Haar measure.

One may rescale all ordinary orbital data and the compact centralizer
data by the same positive centralizer factor, preserving their points
and conjugacy classes. The stable orbital integral scales by the
reciprocal factor. The volume in the elliptic denominator scales by
the factor itself. Integrability is also preserved under finite
nonzero measure scaling.

`hasStableOrbitalValues_of_unitDensity` applies these calculations to
send any given common positive scale to one and recover Kottwitz's
stable formula for the original data. The formula being transported
is Lemma 3.1 of R. Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), p. 659.
[Original article](https://doi.org/10.1007/BF02100620)

`harrisKottwitzUnitDensityReduction` proves
`HarrisKottwitzUnitDensityReductionStatement`: for every ambient measure and
function, `HasStableOrbitalValuesAtUnitDensity` (the formula required only for
stable-class measure data at density scale one) implies
`HasStableOrbitalValues`. The uniqueness and transport of trace-density
normalized Haar measures used for the centralizers are in
`HarrisKottwitzTraceDensityTransport`.
