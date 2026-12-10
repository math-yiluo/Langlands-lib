# Finite adelic lifts of principal units under the norm

Let \(L/K\) be an extension of number fields and let \(a\in K^\times\).
`cofiniteFiniteAdeleNormLift` chooses a finite adele of \(L\) with integral
coordinates everywhere and norm equal to the principal adele of \(a\) at
almost every finite place of \(K\).

Outside the ramification support and the support of the principal divisor
of \(a\), choose one place above each finite place of \(K\). The unramified
local norm on units supplies its coordinate. Put \(1\) at the remaining
places of \(L\). The formula for the finite adele norm is the product of
the local norms above each base place.

`norm_finiteAdeleTensorEquiv_apply` identifies this formula with the
determinant norm on \(\mathbb A_{K,f}\otimes_K L\). Evaluation in the
finite adele factor commutes with the determinant norm. The completed
tensor comparison then splits the norm into the local factors.
`exists_cofinite_adelicTensorNorm` applies the inverse of the finite
adele tensor equivalence to the chosen lift.
