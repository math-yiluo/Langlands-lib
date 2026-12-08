# Proof of transfer from fixed real compact coordinates

The theorem `realCompactPresentationTransfer` proves
`RealCompactPresentationTransferStatement` for real blocks `π`, a permutation
`σ` and a meromorphic family `P` of operators from `π` to the permuted blocks.
Fix exponents `x` for the fixed spaces of sections and a point `s`. Assume
that the scalar `d` is entire with `d s ≠ 0` and that the family `T` of
linear maps on the fixed spaces is weakly entire. Assume also the cleared
comparison `P.den t • compactRestriction (T t f) = d t • P.chartNumerator t
(compactRestriction f)` for every parameter `t` and section `f`.

The candidate numerator is the fixed linear map transported to the
source and target exponents. Injectivity of compact restriction turns the
chart comparison into a cleared operator equality. This equality gives
equivariance wherever the denominator of `P` is nonzero.

At any parameter the proof takes a complex line to a point where that
denominator is nonzero. On the fixed spaces at the starting parameter,
the transported numerator is weakly analytic. The compact actions are
constant and the Lie actions are affine. Testing the equivariance
identities with algebraic duals gives analytic scalar identities, which
extend from a neighborhood of the regular point along the whole line.
The resulting equivariance defines the numerator at the starting
parameter.

A linear left inverse to source compact restriction defines the
numerator on the full compact chart. Its scalar evaluations are entire
by the weak analyticity assumption. The transported numerator and the
denominator `d` then give the claimed presentation.
