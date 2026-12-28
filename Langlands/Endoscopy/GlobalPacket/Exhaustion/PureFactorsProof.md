# Integrating matrix coefficients of separated tests

`pureFactors` proves `PureFactorsStatement`. The proof uses `AdelicHaarFactors.ambient_eq_smul` to account for the Haar ratio for every enlargement of the initial set. It applies the continuous linear functional $\langle x,-\rangle$ to the defining strong integral, both globally and at each place.

First, enlarging the displayed set preserves `SeparatedTest`. If a newly displayed coordinate fails its subgroup condition, the corresponding indicator is zero. If all the added coordinates satisfy the condition, the new factors are one.

For the scalar integral over an enlarged set $V$, enumerate $V$ by a finite ordinal and pull the integral back by `finiteSetDecompositionFin`. Move the Haar ratio into the integrand. The coordinate formulas for this equivalence express the resulting integrand as the product of the displayed functions and an indicator on the complementary subgroup. This indicator has integral one for the normalized tail measure. Product integration, then finite product integration and reindexing, give the asserted product of scalar integrals.

Finally choose $V$ containing both initial sets, the prescribed finite set, all exceptional places for the reference vectors and the deviations of the two elementary tensors. Under the outside subgroup condition the moved second vector and the first vector are both the reference vector off $V$. Thus their local pairings there are one. The elementary pairing formula reduces to a product over $V$, and the scalar calculation applies to each local test multiplied by its matrix coefficient. If the outside condition fails, the test already vanishes.
