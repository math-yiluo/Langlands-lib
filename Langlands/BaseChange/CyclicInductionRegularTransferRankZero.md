# Regular-support transfer in rank zero

`cyclicInductionRegularTransferRankZero` proves the specialization to
`m = 0` of the two transfer assertions in
[`CyclicInductionRegularTransferStatement`](CyclicInductionRegularTransferStatement.md).
It treats the two fields in independent universes. This specialization
follows directly from the Weil formula in
[`QuotientMeasure`](../Analysis/Local/QuotientMeasure.md) and the transfer
factor definitions in [`CyclicInductionTransfer`](CyclicInductionTransfer.md).

Both groups have one element, whose characteristic polynomial is `1`.
It is regular semisimple and its Weyl discriminant is `1`. The cyclic
resultant product is also `1`. In rank zero the assumed eigenrelation
says that the cyclic generator fixes `e₀`. The fixed-field property of
`IsCyclicAlgebra` supplies a nonzero scalar in the base field that maps
to `e₀`. The transfer factor is therefore the value of the character
on this unit, so it is nonzero.

The determinant character is trivial on the one-point general linear
group, so both orbit functions are constant. The Weil formula on the
constant function `1` gives
`ν(univ) τ(univ) = μ(univ)` for each quotient measure `ν`, centralizer
measure `τ`, and ambient Haar measure `μ`. The equality of the two
centralizer pushforwards gives the same positive finite centralizer mass
on both sides. After multiplying by this mass, the matching equation is
\[
\Delta(1)\,\mu_G(G)\,\phi(1)=\mu_H(H)\,f(1).
\]
The two ambient masses are positive and finite. For either transfer
direction, solve this equation for the requested function value and use
that value as a constant Schwartz–Bruhat function on the corresponding
one-point group. The converse in this specialization requires only the
nonvanishing already used in this equation.
