# Split good primes for a Harris compact open level

The auxiliary prime in the regular Hecke isolation argument can avoid any prescribed finite
set of rational primes. `exists_splitImaginaryQuadratic_prime_not_mem` first proves this for
splitting in an imaginary quadratic field. Apply Chebotarev to the identity automorphism,
also excluding the primes dividing the discriminant. The residue Frobenius is the identity,
so the inertia degree is one. The ramification index is one by the discriminant condition.
The fundamental identity in the quadratic extension then gives two distinct places.

`exists_splitGoodPrime_not_mem` also excludes the bad primes for the given compact open
level, using Kottwitz's good-prime conditions (1992, pp. 655–656). The image of the
imaginary quadratic field in the CM field is quadratic and totally imaginary by the field
isomorphism. A rational prime that splits in this image splits every place of the real
subfield above it in the CM extension. The good-prime condition supplies the unramified
chart and expresses the original level as a product of the chart level and an away subgroup.
