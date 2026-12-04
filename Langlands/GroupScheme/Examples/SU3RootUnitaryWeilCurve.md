# Linear curves in the integral coordinates of restricted unitary charts

The integral chart of the unitary root group in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §C.4 has vector and central
coordinates in the integer ring \(O\) of the double-root field.
`IntegralChart.linearCurve` uses the affine Weil restriction from \(O\)
to the base ring \(A\). For vector coordinates \(\alpha_i\) and central
coordinate \(\beta\), the curve has tensor coordinates
\(\alpha_i\otimes X\) and \(\beta\otimes X\) over \(A[X]\).

Evaluation at \(b\in A\) reduces these tensors to \(b\alpha_i\) and
\(b\beta\) under \(O\otimes_A A\simeq O\). `linearCurve_eval` checks this
identity in the integral-section coordinates by the naturality of the
two coordinate equivalences. The affine spectrum comparison and the
identity-section comparison induce the same coefficient map over \(O\).
The curve passes through the identity at \(b=0\). Evaluation at
\(\varepsilon\) therefore gives an integral tangent vector in the kernel
of reduction from the dual numbers to \(A\).
