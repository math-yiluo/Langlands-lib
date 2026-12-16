# The inducing character of a continued Weyl section

`weylCharacter c χ` pulls an adelic Levi character back along the Levi
map of a Weyl conjugation. The construction here applies to Weyl indices
whose source and target are the same standard parabolic.

`IsInducingCharacter.convolution` proves that induced convolution preserves
the normalized character law. The two parameter powers from twisting and
untwisting cancel inside the integral. `IsInducingCharacter.intertwining`
applies `intertwiningOperator_levi_mul` with `intertwiningStabilizerModulus`
to the defining integral. Moving a Levi point inside the integral evaluates
the original character at its conjugate. The source half modulus cancels,
leaving the target half modulus and the transported character outside.

`weylSection_regular` identifies the pointwise Weyl sum with this operator
applied to the induced convolution in a sufficiently positive chamber.
`intertwiningIntegrability` gives a threshold for each summand of the
convolution. A common upper bound and `standardThreshold` allow the use
of `intertwiningOperator_sum_mul` throughout one chamber where the expansion
identity also holds.

`weylSection_meromorphic` uses the intersection of the coefficient domains
indexed by the summands, so the domain is the whole parameter space for
an empty sum. For a norm-one Levi point the half modulus is one.
`weylSection_eigen` compares the translated sum to the original sum times
the transported character on a nonempty open set of regular parameters.
Uniqueness of meromorphic continuation gives equality at every imaginary
parameter. Continuity and unipotent invariance of the convolved function
used in the integral formula follow from its finite expansion.

Finally, for a commutative Levi and a square-integrable chart,
`weylGram_eq_zero_of_character` applies `weylGram_eq_zero_of_distinct`.
Unitarity makes inequality of the character values on one norm-one Levi
element sufficient for vanishing. The result allows different inducing
functions, characters, convolutions and line parameters.
