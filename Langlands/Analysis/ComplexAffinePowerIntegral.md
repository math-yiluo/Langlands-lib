# Inverse powers along complex affine lines

`ComplexAffinePowerIntegralBoundStatement` bounds the integral on \(\mathbb R\) of \(|a+i(b+ct)|^{-s}\) when \(a>0\), \(c\ne 0\) and \(s>1\). The bound is \(2^s\cdot 2a^{1-s}/((s-1)|c|)\), independent of the imaginary translate \(b\).

The proof uses \(|a+i y|\ge (a+|y|)/2\), from the separate bounds on real and imaginary parts. The affine substitution \(y=b+ct\) gives the factor \(1/|c|\). The integral of \((a+|y|)^{-s}\) is twice the integral on the positive ray, computed by the one-dimensional inverse power formula.

On the positive ray a nonnegative real slope only increases the norm. This gives `complexAffinePowerIntegralBound_Ioi` with the same bound. The theorem `complexAffinePowerIntegralBound_orthant` allows the positive real part to be a positive affine function of orthant coordinates and the imaginary translate to depend on those coordinates. After integration in the line direction, `affineOrthantPowerIntegral` computes the remaining majorant at exponent \(s-1>n\).
