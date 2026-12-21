# Arthur's scalar for one archimedean grade

AGIKMS, arXiv:2410.13504v3, §1.7 p. 25 and Appendix A.6 p. 151,
multiply the unnormalized integral by \(\gamma_A(0)/\epsilon(1/2)\).
For a single graded constituent with shift \(w\), write \(D=1/L\).
`ArchimedeanFactors.arthur` expresses this multiplier as
\[
 C(w)=\frac{\epsilon(w)}{\epsilon(1/2+w)}
           \frac{D(w)}{D(1+w)}.
\]
The constituent is to be taken on the dual of the specified radical
quotient representation. The shift already includes the degree of the
constituent. The separate scalar for the choice of lift is absent here.
The expression uses Lean's total division. It represents a meromorphic
function, nonzero on some punctured neighborhood of every point by
entireness and isolated zeros of the two denominators of \(L\), and
nonvanishing of epsilon. A quotient at a common zero need not compute
the regularized value.

The following consequences use the block formulas in
`Langlands.LocalFactor.ArchimedeanPresentation`. For \(a\) the additive
character scale and \(n\) the Weil dimension, the epsilon quotient is
\(|a|^{-n/2}\) over the reals and \(\|a\|^{-n}\) over the complex numbers
with the ordinary complex norm. The proof cancels the factors independent
of \(w\) on each block. The exponent changes by \(-1/2\) for a real
character and by \(-1\) for a complex character or its real induction.
Multiplication over the list removes all dependence on the constant
measure scale \(c>0\) in epsilon.

For unitary blocks `RealBlocks.arthur_conj` and `ComplexBlocks.arthur_conj`
give \(C_{X^\vee}(\bar w)=\overline{C_X(w)}\).
Duality negates the imaginary exponents while preserving real parity and
absolute complex weight. Conjugation of the two archimedean gamma functions
therefore gives conjugation of \(D\) on each block. The scale is real and
the dual has the same dimension. In particular, at imaginary arguments
the opposite shift is the conjugate shift. This calculation concerns the
scalar and does not identify the measure of the intertwining integral.
