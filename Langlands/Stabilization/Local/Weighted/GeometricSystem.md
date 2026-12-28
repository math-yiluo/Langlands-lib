# Comparison on the geometric subspace

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.9(5), pp. 211–212, gives the comparison at a point and extends the integral with a system of functions to geometric distributions. The following definitions use the fixed measures of `PointMeasures` and the ordinary induction intervals of `MeasuredSystem`.

`scalar` gives the coefficients of the comparison at one. `ClassInvariant` asks that they be unchanged on each rational conjugacy orbit for the relevant Levi flats. The compatibility of the supplied scalar data is an explicit hypothesis here. For any fixed coefficient function $c$, `fixed` is the linear map taking the sum, weighted by $c(K)$, of the ordinary rows after induction by the normalized constant terms. The ordinary rows use their ambient linear extensions. For compatible measured data the induced point inputs are geometric by `MeasuredSystemLaws`, and their linear combinations remain geometric.

`systemIntegral` sends a source geometric distribution to the finite combination of comparison functionals specified by `PointMeasures.coefficients`. This formula is used with the generation and compatibility hypotheses of `GeometricSystemLaws`, which ensure that the value is independent of the finite presentation. In particular the value is a linear functional on the ambient invariant test quotient.
