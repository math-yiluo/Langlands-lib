# The exchange remainder at a fixed label for rational GL₂

`glTwoFixed` proves `GLTwoFixedStatement` with the common measured Borel
data and induction inputs from `glTwoTrace`. The determinant identifies the real character dual
with the real line and gives a continuous linear coordinate.

For either datum, `fixedExchange` uses the trace estimate on the inducing
torus from `glTwoTrace` in `fixedSeparation`. The conditional separation
clause of `glTwoTrace` plays no role. The finite enumerations
agree by uniqueness of the `Fintype` structures. The split character is
trivial, so the label is unchanged and `SelectedFourier.shift_one`
removes the shift in the integrated operator. The formula for `splitTest`
at zero gives the same test on the slice in both summands, namely \(f\)
in the ordinary case and \(f/2\) in the pinned case.

There is only one proper pair. `properCoefficient` with `leviWeylCount`
identifies its orbit size times semistandard weight with the exchange
coefficient \(1/4\). Reducing the finite sum to that pair gives
\(\tfrac14\operatorname{tr}(X)\) both in the integral identity for all
realizations and in the separation of the coefficient. Here \(X\) is the
proper fibre operator for the normalized test on the indicated slice. The
central determinant enters once, in that test.
