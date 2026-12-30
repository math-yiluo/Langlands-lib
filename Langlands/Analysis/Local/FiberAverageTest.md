# Testing the normalization of integration along group fibers

For a homomorphism \(p:C\to G\), write \(A\) for the measurable average
of a nonnegative measurable function \(f\) along the translates of
\(i:K\to C\) with a given measure on \(K\). Thus
\[
 A(p(x))=\int_K f(i(k)x)\,dk,\qquad A=0\quad\text{off }p(C).
\]
`FiberAverage` records these conditions, including measurability of both
functions. It only requires the displayed average to hold. In particular
the argument does not need a theorem identifying a scheme-theoretic
kernel with a subgroup of points.

This is an internal test for the normalization in the two Weil formulas
of `OpenProjection.SameKernel` in `QuotientKernelCancellation`.
The proof uses Tonelli's theorem and translation invariance as in
Mathlib's `MeasureTheory.Group.LIntegral`. The groups are measurable with
jointly measurable multiplication on \(C,G\) and measurable inversion on
\(G,K\). The homomorphisms \(i,p\) are measurable. The measures are s-finite. The source measure is invariant on
both sides, the target measure is left invariant and invariant under
inversion, and the fiber measure is invariant under inversion.

For a second pair \(g,B\), `FiberAverage.cross` proves
\[
 \int_C f\,dc\ \int_G B\,dg
   =\int_C g\,dc\ \int_G A\,dg.
\]
First integrate \(f(x)B(p(x)y)\) in \(x\). For \(y=p(z)\), expand
the average, exchange the integrations and change variables by
\(x\mapsto i(k)xz\). Replacing \(k\) by its inverse gives the integral
of \(g(x)A(p(x)y^{-1})\). If \(y\) is outside the image both integrands
vanish. Integrating in \(y\), using inversion and left translation on
\(G\), gives the formula.

`FiberAverage.integral_eq_of_tendsto` applies this identity to a family of
test pairs along a nontrivial filter. If the ratio of the real values of
the target and source integrals tends to one, it is eventually positive.
Both test integrals are then finite and nonzero. Cancel the source test
integral and pass to the limit in the extended nonnegative reals. The
conclusion is equality of the integrals for every averaged pair, even
when the integrals are infinite.
