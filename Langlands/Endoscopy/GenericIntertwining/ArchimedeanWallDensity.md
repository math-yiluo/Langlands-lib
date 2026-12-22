# Opposite products for a single archimedean grade

This is the scalar calculation for the Arthur normalization of AGIKMS,
arXiv:2410.13504v3, §1.7 and Appendix A.6. It uses the archimedean
gamma conventions in `Langlands.LocalFactor.Archimedean.RealSwapGamma`.
Write \(C_X\) for `arthur` of a graded constituent \(X\). Whenever the
reciprocals of \(L_X(1+w)\) and \(L_{X^\vee}(1-w)\) are nonzero,
`RealBlocks.arthur_mul` and `ComplexBlocks.arthur_mul` compute
\[
 C_X(w)C_{X^\vee}(-w)=\operatorname{density}_X(a,w).
\]
The right side is a product over blocks times \(|a|^{-n}\) for a real
Weil representation of dimension \(n\), or \(\|a\|^{-2n}\) for a complex
one. These powers come from multiplying the two epsilon quotients.
`density_imaginary` identifies the result with \(|C_X(w)|^2\) throughout
the imaginary axis, including zeros, by regularity at the two shifted
arguments and dual conjugation.

For a block with exponent \(b\), put \(z=w+b\). A complex character of
absolute weight \(k\), or its induction to the real Weil group, contributes
\[
 \frac{k/2+z}{2\pi}\frac{k/2-z}{2\pi}.
\]
This follows by the recurrence for the reciprocal complex gamma factor.
For a real character of parity \(e\) the factor is `realPair e z`, the
product at \(z,-z\) of \(\Gamma_\mathbb R(1+e+z)/\Gamma_\mathbb R(e+z)\).
The reciprocal real gamma function \(D\) satisfies
\[
 D(1+z)D(1-z)=\cos(\pi z/2),\qquad D(z)D(2-z)=\sin(\pi z/2).
\]
Using \(D(z)=zD(z+2)/(2\pi)\) gives the even factor
\(-z\tan(\pi z/2)/(2\pi)\) and, for \(z\ne0\), the odd factor
\(z\cot(\pi z/2)/(2\pi)\), expressed as quotients in Lean.
At \(z=it\) these become \(t\tanh(\pi t/2)/(2\pi)\) and
\(t\coth(\pi t/2)/(2\pi)\). At zero the odd factor is \(1/\pi^2\)
by the duplication formula. The complex factor at \(it\) is
\(((k/2)^2+t^2)/(2\pi)^2\).

The calculation computes the density from the normalizing factors alone.
Comparison with the operator obtained by composing the unnormalized
integrals also requires the quotient measures and the inducing representation.
