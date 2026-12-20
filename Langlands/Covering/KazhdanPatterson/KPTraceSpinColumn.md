# The column comparison with a spin lift

Write \(H(t,w,x)\) for the matrix with first row \((t,w)\), lower right
block \(\operatorname{diag}(x)\) and zero remaining first-column entries.
For \(t>0\) and \(x_i>0\), `exists_spinColumn` gives a continuous family
\(s(w)\) in \(\operatorname{Spin}(k+1)\) satisfying `IsSpinColumn`.
It projects to the orthogonal polar factor of \(H(t,w,x)\) and starts at
\(s(0)=1\). Indeed the determinant is \(t\prod_i x_i>0\), the polar factor
at zero is the identity, and the row parameter space is simply connected
and locally path connected. The spin covering thus gives the lift.

Conjugating the matrix by a coordinate reflection with signs \(d_j\)
replaces \(w_j\) by \(d_0d_{j+1}w_j\). This orthogonal change of variables
preserves volume, as its determinant has absolute value one. Covariance of
the polar factor now lets `integral_realSpinUnit` remove all nonscalar
Clifford coordinates against any integrable weight depending only on the
squared entries. In the simple spectral domain `IsSpinColumn.trace_eq`
identifies the scalar coordinate with `realColumnWeight`. The determinant
formula of `KPTraceSpinTrace` supplies the square identity for every pair of
singular frames, and the sign follows from `realColumnWeight_of_continuous`.

## Integral formula

Let \(W(z)=\texttt{triangularWeight}\ 2\ z\), let \(a,d_i>0\) with distinct
\(d_i\), and take \(s\) for \(t=a^2,\ x=d^2\). Assume \(F,G\) are complex
measurable functions of the row, \(G\) integrable and invariant under
coordinate sign changes. Suppose
\[
 F(v)=\sqrt{W(u^2)}\,G(w)
\]
whenever \(H(a,v,d)\) and \(H(a^2,w,d^2)\) have real singular frames with
singular values \(u\) and \(u^2\), respectively, and \(u^2\) is strictly
increasing. For a real linear map \(p\) from the Clifford algebra into
\(\mathbb C\), `integral_spinColumn` proves
\[
 p(1)\int F(v)\,dv =
 \sqrt{W(d^2)}\int p(\operatorname{unit}(s(w)))G(w)\,dw .
\]
After the reflection reduction, apply `integral_real_column_sq` with the
two systems of row coordinates indexed by the same product slice. The
singular frames of `KPTraceRealFrames` realize \(u\) as the entrywise
positive square root of the new spectrum. The scalar trace supplies
`realColumnWeight` and the ratio \(W(u^2)/W(d^2)\) is `columnWeight` by
`columnWeight_mul_triangularWeight`. This gives the pointwise identity
required in that change of variables.
