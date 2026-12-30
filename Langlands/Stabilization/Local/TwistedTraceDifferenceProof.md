# From the imaginary torus to the compact comparison

`twistedTraceDifference` proves
[`TwistedTraceDifferenceStatement`](TwistedTraceDifference.md).
The two hypotheses `VanishingTrace` supply separate continuations
and separate rapidly decreasing coefficient families. The argument
first recovers `LinkPair.TraceDifference` for **any** capturing set.
It uses regular invariant comparison only in the final implication.

## Subtracting the series

Fix a trace \(\chi\), a test \(f\) and a finite set \(s\) capturing
\(q=\theta(f)-\theta^{\mathcal E}(f)\). For a height \(y\notin s\),
every orbital evaluation of \(\operatorname{component}_y(q)\) is
zero. At height \(y\) this follows from capture, and at other heights
the component indicator vanishes. A representative of this compact
class thus lies in the intersection of the evaluation kernels, so
the component itself is zero in the quotient.

Write \(Z,Y\) for the ordinary and endoscopic continuations. By
`fourierSeries`, rapid decrease gives summability of both series on
the imaginary torus. Subtract them term by term. Linearity and the
preceding vanishing leave only exponents in \(e(s)\), where \(e\) is
the additive identification of heights with the lattice. Reindexing
by its injectivity and restricting each monomial to the zero contour
give
\[
 Z(i\mu)-Y(i\mu)=p(i\mu),\qquad
 p=\sum_{y\in s}\chi(\operatorname{component}_y(q))\,m_{e(y)}.
\]
Here \(m_x(i\mu)=e^{i\langle\mu,x\rangle}\) has positive phase.
The finite sum belongs to the regular subalgebra.

## Clearing denominators twice

The rationality clauses of both `Vanishes` witnesses and
`isCorootRational_sub` give a product \(D\) of allowed coroot factors
and a regular numerator \(g\) with \((Z-Y)D=g\) where \(D\ne0\).
In `compare_continuations` the regular function used for inversion is
\[
 H=(g-pD)D.
\]
On the imaginary torus the first factor vanishes wherever \(D\ne0\).
At every other point of that torus the second factor vanishes, even
though the numerator identity is only available off the divisors.
All unshifted Fourier coefficients of \(H\) are therefore zero.
With the full lattice and probability Haar measure, `regularChamber`
reconstructs \(H\) on the entire complex torus from those coefficients.
Where \(D\ne0\), cancellation first gives \(g=pD\) and then \(p=Z-Y\).
Together with the original chamber vanishing witnesses, this gives
`LinkPair.TraceDifference`.

## Compact integrals

Assume now the regular invariant comparison. Apply
[`twistedConditional`](TwistedConditionalProof.md) with the trace
difference just proved, the sign symmetry and partition, the tested
descents and joint separation. This yields equality of the two theta
maps. Under the two orbit laws,
[`twistedRegularTransfer`](TwistedRegularTransferProof.md) gives one
family of measured rows for which this theta equality and invariant
comparison imply compact comparison for every supported lift. The
finite lift supplied there satisfies `Carries` because `R.regular`
places every label of an ambient-regular point in `R.locus`.
