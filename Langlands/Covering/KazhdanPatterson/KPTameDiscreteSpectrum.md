# The covering discrete contribution to the word comparison

`exists_kpTameOutside` chooses a finite exceptional set. Outside every larger
finite set all places are tame and one may choose uniformizers with the
standard coset generation property. This uses cofiniteness of tameness and
`exists_kpStandardGenerators` in each characteristic zero completion.

`KPSphericalCuspidalFamily.CoverWordSpectrum` records a bound for each
standard Hecke scalar on the support of a weight, a convergent expansion
for each word trace, and the identification of the prescribed lift fibres
on that support by equality of the outside parameters.

Under Mezo's first assumption and continuity of the field identifications
in both directions, `KPTraceCoverData.tameDiscreteSpectrum` establishes this
property for the trace weights associated to an orthogonal decomposition of
the discrete spectrum and a trace class operator whose image is discrete,
genuine and fixed by the indicated outside levels. The traces are those of
the outside word operators composed with the given operator. `tameWordTrace`
provides the bound and trace expansion. For each cuspidal family member,
`hasTameLiftParameter_cuspidal` and `hasTameLiftParameter_iff_scalars`
identify the standard scalars, giving the fibre criterion by
`tameTraceWeight_parameters`.

`CoverWordSpectrum.compare` combines such a spectrum with linear cuspidal and
signed correction expansions, assuming their parameter conditions, bounds
and the trace difference formula for every word. Taking the maximum of the
three bounds and using the stated sums gives `SupportedWordComparison`.
The construction of the initial operator and the trace difference formula
are separate inputs.
