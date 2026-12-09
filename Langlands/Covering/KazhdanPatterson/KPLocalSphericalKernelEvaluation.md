# Evaluation against the kernel of the long intertwining integral

`kpLocalSphericalVector_mem_kpLocalInducedFunctions` uses the transformation laws of the
local spherical vector and openness of the lifted integral level to put the vector in the
scalar induced model.

`kpLocalSphericalWhittaker_of_comparisonSection` implements the passage through the long
intertwiner in the argument of Kazhdan–Patterson, *Metaplectic forms*, §I.4, printed pp. 85–87.
If the long integral of `f` is `t` times that of `e`, then the kernel condition applied to
`f - t * e` gives the same relation for the weighted Jacquet values. The inducing law
and bounded phase give integrability of the Jacquet integrand of `f` on the identity
coset. On any other coset where that integrand is nonintegrable, adding the integrable
perturbation from `e` leaves both Bochner integrals zero. The proof uses finiteness of
the torus quotient to subtract the sums. When the Jacquet values of `e` are the inducing character on the identity coset
and vanish on the other cosets, the inverse covariance of `c` evaluates the sum to `c 1`
at the chosen representative. This identifies the weighted Jacquet value of `f` with
`t * c 1` for every kernel coefficient.

`eventually_kpLocalSphericalCharacter_eq_one` uses continuity of the adelic star
character at the identity. A neighbourhood on which the character is within radius
one half of \(1\) contains the elements of the inducing subgroup that lie in the lifted
levels away from a fixed finite set. Every power of a local integral element outside
that set has this property. The complex power estimate from
`ContinuousCharacterProof` gives triviality there, and
`kpLocalSphericalCharacter_eq_one` accounts for the Borel half modulus at tame places.
