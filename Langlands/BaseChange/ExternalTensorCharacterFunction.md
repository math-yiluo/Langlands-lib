# Character densities of external tensor products

For a finite family of second-countable, Hausdorff, locally compact, totally
disconnected groups, take an admissible complex representation, a linear
endomorphism and a twisted character density on each factor.
`ExternalTensorCharacterFunctionStatement` says that the pointwise product of
these densities represents the twisted distribution of the external tensor
product with the tensor product endomorphism. The density is locally integrable
and represents the distribution for every Borel Haar measure on the product.

This follows from the test-integral characterization of twisted character
densities in Henniart–Lemaire (2011), I.5.1 and II.1.3, and finite-product
Fubini. The Library's `twistedDistribution_external_piTensor` supplies the
finite-rank trace factorization on tensor tests.

`isTwistedCharacterFunction_external` first works with the product of factor
Haar measures. Each compact subset lies in the product of its compact
coordinate projections. Restricting to this product gives the product of the
restricted factor measures, so integrability on the box follows from
integrability of the factors. Local integrability makes integration against the
density a linear functional on Schwartz–Bruhat tests. Fubini gives agreement
with the twisted distribution on tensor tests, which span the test space.
Haar uniqueness and scaling of both the distribution and the integral give
the identity for every Borel Haar measure.
