# Rational conjugacy on joint archimedean tests

In Arthur, *A stable trace formula I*, §4, pp. 61–65, the transfer
sums run over classes. To use these sums on joint smooth tests at
infinity one needs independence of the representatives even for tests
which are not written as products of individual smooth functions.
`InfiniteData.Conjugate` means conjugacy at every infinite place, with
unchanged component labels.

For $t_w=x_w^{-1}s_w x_w$ the coherence of the local quotient measures
gives measure-preserving maps $[y_w]\mapsto[x_w^{-1}y_w]$.
`Integrals.classical_conj` forms the product measurable equivalence and
uses the local sigma-finiteness hypotheses to show that it preserves the
product measure. The two restrictions to the orbits agree pointwise
under this change of variables. Conjugation preserves each Weyl
discriminant, so `Integrals.orbital_conj` gives the same result for the
normalized orbital integrals.

For one row, `sources_cover` and `sources_unique` identify the two
finite products of transversals by conjugacy. `row_independent` reindexes
the sum by this bijection, using the invariance of both the transfer
factors and the orbital forms. Under a change of auxiliary data with
nonzero row multipliers as in (4.5), `match_of_comparison_ne_zero`
uses the comparison of `TargetChange` with transported representatives
and then removes that choice by `row_independent`. The factor comparison
and the comparison of the stable orbital integrals remain hypotheses.
