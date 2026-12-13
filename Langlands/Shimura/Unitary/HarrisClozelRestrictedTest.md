# The restricted test in geometric and spectral coordinates

`restrictedTest` multiplies the local functions at a finite set of places
and imposes membership in the level subgroups at every remaining place.
It satisfies `IsAdelicFactorization` by definition. `infiniteProductTest`
multiplies the functions at the infinite places after projection from the
infinite adelic group.

When the selected places consist of every infinite place and a set $S$ of
finite places, `restrictedTest_eq_spectral` identifies the result with
`L2Factorization.restrictedTest` using `infiniteProductTest`. It requires the
Schwartz–Bruhat functions to agree with the given functions on $S$ and the
open subgroups to agree with the given subgroups off $S$. No condition on
subgroups at places in $S$ enters this identity.

## Origin and proof

This is a direct comparison of `IsAdelicFactorization` from
`GeneralLinearBaseChangeLocal` and the test in `L2Factorization.TraceTransfer`.
Split the product by `Finset.prod_disjSum`. The identity
`atInfinitePlace_eq_atPlace_infinite` identifies the infinite projections.
The two agreement hypotheses identify the remaining finite product and the
indicator set, respectively.
