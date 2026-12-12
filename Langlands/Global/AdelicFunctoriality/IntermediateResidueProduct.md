# Reduction through an unramified intermediate field

In a tower of number fields, reduction at a prime of the bottom field
unramified in the middle field splits as the product of reductions at the
middle primes above it.

For $K \subset F \subset E$ and $v$ a finite place of $K$ with ramification
index one at all $w$ of $F$ above it, `intermediateResidueEquiv` identifies
$\mathcal O_E/v\mathcal O_E$ with the product of
$\mathcal O_E/w\mathcal O_E$ over these places. The proof uses
`Ideal.map_algebraMap_eq_finsetProd_pow` to factor the extended prime in
$F$. Extension to $E$ preserves multiplication and comaximality, so
`Ideal.quotientInfRingEquivPiQuotient` gives the equivalence. There is no
ramification hypothesis on $E/F$.

`completedTensorResidueEquiv` identifies the same source with the special
fibre of the completed coefficient tensor. It follows by tensoring the
quotient, applying `adicResidueEquiv` on the base, and cancelling the base
change. Both identifications have explicit formulas on classes of integers.
