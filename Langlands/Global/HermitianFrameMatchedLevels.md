# Matching the two finite line levels

`HasFrameLineNormalization` formulates a relation between the finite
similitude measure μ and a finite adelic line measure ρ. For each positive
congruence level of every stable order, take its preimage under the line
inclusion and its image under the multiplier. The ρ-mass of the preimage
times the value of a function v on the image must equal the μ-mass of the
level times `frameLineWeight`. The value of v must be positive and finite
on these images. This definition only prescribes values on the indicated
sets. It does not assert the existence of a measure on the multiplier group.

`exists_frameMatchedOrders` concerns a simple finite dimensional rational
algebra with second-kind involution σ and a σ-stable order Λ. One line has
an adjoint τ, the other has adjoint σ. The two finite similitude Haar
measures are trace compatible at Λ. Take a basis of its integral skew lattice.
A common scaling M, twice the product of denominators for the inverse
coefficients, gives two even weighted lattices. Their split orders satisfy
`IsFrameSuborder.multiplier_eq` and `frameLineWeight_mul_eq`. The proof
combines these divisibility conditions with those of
`IsEvenFrameLattice.preimage_congruencePoints`. For every sufficiently
divisible positive N, the two preimages are precisely the weighted line
levels at NM, the multiplier images are equal, and the weighted finite
similitude masses are equal.

With the real basis induced by the integral skew basis and the same v on
both sides, `HasFrameLineNormalization.matched` cancels the common value of
v. It gives equal line masses on a family cofinal for divisibility, as in
`MatchedFrameLineLevels`.
