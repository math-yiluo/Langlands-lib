# The local orders of the conductor ideal and its absolute norm

For a nonzero ideal `𝔄` of the ring of integers `𝓞 K` and a finite place `v`:

- `idealOrder 𝔄 v` is the exponent `e_v` of the prime `v.asIdeal` in `𝔄`, defined with `Associates.count` on the factorization of `𝔄`.
- `le_pow_idealOrder` and `not_le_pow_succ_idealOrder`: `𝔄 ⊆ 𝔭_v^{e_v}` and `𝔄 ⊄ 𝔭_v^{e_v+1}`.
- `intValuation_le_of_mem` and `exists_intValuation_eq`: every element of `𝔄` has `v`-adic valuation at most `exp(-e_v)`, and some element has valuation exactly `exp(-e_v)`.
- `one_le_idealOrder` and `idealOrder_eq_zero`: `e_v ≥ 1` when `𝔄 ⊆ 𝔭_v`, and `e_v = 0` otherwise.
- `absNorm_eq_prod_idealOrder`: if the primes containing `𝔄` are those of `S`, then `N(𝔄) = ∏_{v ∈ S} N(𝔭_v)^{e_v}`, from the factorization `Ideal.finprod_heightOneSpectrum_factorization`.
