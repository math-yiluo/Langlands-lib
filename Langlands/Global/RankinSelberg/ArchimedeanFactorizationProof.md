# Archimedean factorization of the partial Rankin–Selberg integrals

`Langlands.Global.RankinSelbergGlobal.archimedeanFactorization` proves
`ArchimedeanFactorizationStatement` in the number-field and presentation universes.
The proof applies
[`archimedeanFactorizationOrdinaryReduction`](ArchimedeanFactorizationOrdinaryReduction.md)
with the infinite Whittaker slice comparison and the real-place functional equations.
It supplies the ordinary nonzero tests for unequal ranks at the real and complex places
and for equal positive rank at the real places. At complex places in equal positive rank,
it obtains the tests from normalized generation of the local integrals and surjectivity
of the Whittaker restriction map. The reduction uses the local functional equations
to transfer nonvanishing to the dual integrals and includes the equal rank-one case.

The factorizations implement the product of local integrals at the exceptional finite
places and at infinity used by Cogdell in the proof of Theorem 4.1, printed pp. 219–220
(PDF pp. 222–223), source `cogdell-2004-analytic-theory-gln`. The reduction's paired
page gives the local conventions and the integration over the integral quotient classes.
