# Compact models with a rapidly decreasing family of kernels

For a spectral parameter `ξ` in a normed additive group `E` and two coordinates `x,y` in `X`, let `f ξ (x,y)` be a smooth complex-valued function of a variable `v` in a real normed space, vanishing off the fixed set `K`. `SchwartzModelKernel` requires joint continuity and bounds for every derivative in `v` multiplied by every nonnegative integral power of `1 + ‖ξ‖`. These bounds are uniform in `ξ,x,y,v`. No derivative in `ξ` is required.

Assume `K` compact and apply a continuous complex-linear map `ρ` from continuous functions on `K` to operators on a complex Hilbert space `H` to the restricted functions. The result `kernel` is a continuous family of continuous operator-valued kernels. For `X` compact with a Borel probability measure `ν` and either `X` or `H` second countable, `operator` gives the corresponding norm-continuous family on `L²(X,ν;H)`.

Suppose `ρ` gives a Hilbert–Schmidt operator for every smooth test vanishing outside `K`. The theorem `rapid` shows that the integral operators are Hilbert–Schmidt and, for any Hilbert basis and any natural number `q`, their Hilbert–Schmidt norms are bounded by `C (1 + ‖ξ‖)⁻ᑫ` with `C` independent of `ξ`.

This internal estimate uses `weighted` to multiply the tests by `(1 + ‖ξ‖)ᑫ`. The derivative bounds make the weighted family bounded in the sense of `BoundedSmoothTests`. Its uniform estimate bounds the finite sums of squared norms for the adjoint kernels. The weight is real and positive, so division gives the required decay for those sums after taking square roots. `continuousOperatorKernel_hilbertSchmidt_le` passes the bound to the integral operator.
