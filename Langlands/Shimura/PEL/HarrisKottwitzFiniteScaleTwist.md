# Finite character twist for the Harris quotient test

Restrict the adelic scale character in `HarrisKottwitzQuotientTest` to the finite
factor. Its value at a finite point is the inverse of the real central character
evaluated at the associated positive scalar. This is the finite character twist
for passing from automorphic forms with inverse central character to forms
invariant under the positive split centre in Kottwitz's trace comparison.

The positive finite scale is locally constant and
`finiteScale_eq_one_of_mem_compact` gives its triviality on compact subgroups.
Consequently the character twist preserves fixed vectors at every compact level,
and the weighted test preserves bi-invariance. The general representation twist lemmas give
preservation of admissibility and irreducibility. The factor in the weighted
test is inverse to the twist, so the two factors cancel in the pointwise
integrand of the finite action.

The scale formula comes from the multiplier product formula in
`HarrisKottwitzQuotientTest`. The application is the finite test comparison
in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), §4, Lemmas 4.1 and 4.2.
