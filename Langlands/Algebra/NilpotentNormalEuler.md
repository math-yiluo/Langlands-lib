# Transverse Euler weights at a nilpotent element

For an adjoint-nilpotent element \(x\) of a finite-dimensional real Lie
algebra with nondegenerate Killing form, `nilpotentNormalEulerData_nonempty`
gives an element \(h\) satisfying \([h,x]=2x\) and an
\(\operatorname{ad}h\)-invariant complement \(W\) to
\(\operatorname{im}\operatorname{ad}x\). It supplies an eigenbasis on \(W\)
with nonpositive integral Cartan weights.

The proof uses Jacobson–Morozov and the split polynomial for the Cartan
operator on the raising cokernel. Its distinct roots imply that the
quotient operator is semisimple. The semisimple part of the ambient
Cartan derivation is inner, has the same action on the quotient and
still acts on \(x\) with weight two. It admits an invariant complement
and the split annihilator supplies the required basis there.

`dilation` is \(1-\operatorname{ad}(h)|_W/2\). Its weights are
\(1+j/2\) for the corresponding nonnegative indices \(j\). The trace
of \(\operatorname{ad}h\) on the orbit tangent space equals its
dimension by `RaisingRangeTrace`. Skewness for the Killing form gives
ambient trace zero. The resulting trace of `dilation` is
\((\dim L+\dim W)/2\), strictly greater than \(\dim L/2\) when the
ambient Lie algebra is nonzero.

This is the transverse Euler term in the analysis of nilpotently
supported distributions in Nolan R. Wallach, *Real Reductive Groups I*,
§8.3.7.
