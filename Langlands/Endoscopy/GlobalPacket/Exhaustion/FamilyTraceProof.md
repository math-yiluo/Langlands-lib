# Proof of convergence and the family trace identity

Restrict the series furnished by `Balance` to the simple sites. Its
summands vanish elsewhere by `traced`. At a simple site the representative
in the compression trace is the underlying Hecke test of the symmetric
coordinate of the family. Apply the packet series of `Assembled` there
and multiply by the site coefficient.

To pass to the dependent sum, apply `summable_sigma_of_nonneg` to the
norms. Each inner series of norms converges by absolute summability of
the complex series at that site. Outside the finite support of the
representatives, each integrated operator vanishes by the integral formula
for `TestAction`, so each trace is zero. The outer series of sums of norms
therefore has finite support. `HasSum.sigma_of_hasSum` now gives the single
series with the original value from `Balance`.
