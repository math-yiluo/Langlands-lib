# A degree bound for complex standard-module intertwiners

For a smooth intertwiner \(f\) from the compact-finite complex standard
module into a jointly continuous Banach representation, the norm of the
underlying value at \(v\) is bounded by
\(C(1+N)^d\|v|_{U(n)}\|_\infty\) whenever the compact profile of \(v\)
has degree at most \(N\).

Use the fixed seed from `ComplexCompactConvolutionEstimate` and choose the
scale \(t=(2A+1)(1+N)^2\), where \(A\) is the uniform constant in the
convolution estimate. Convolution on the space of compact-finite standard
profiles of degree at most \(N\) differs from the identity by an operator
of norm at most \(1/2\). `ComplexStandardCompactOrbitSynthesis` shows that
the image stays in the space of standard profiles, and the convolution
degree theorem bounds its degree. This space is finite-dimensional, so
injectivity implies surjectivity. The inverse has norm at most \(2\) by
the triangle inequality.

Apply the orbit synthesis bound to a preimage of the given profile. The
profile map is injective, so the resulting standard vector is the given
one. The normalizing scalar and the height of the translating matrix are
polynomially bounded in \(t\), and hence polynomially bounded in \(1+N\)
at the chosen scale.
