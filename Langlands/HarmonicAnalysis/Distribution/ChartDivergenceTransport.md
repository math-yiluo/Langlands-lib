# Distributional vector-field derivatives in normalized charts

Let \(e\) be a smooth partial chart between finite-dimensional real
normed spaces and \(V\) an ambient vector field. In the corresponding
coordinate field \(W=(De)^{-1}(V\circ e)\), the derivative of the absolute
Jacobian \(J\) is
\[
WJ=J\big((\operatorname{div}V)\circ e-\operatorname{div}W\big).
\]
Lean derives this by differentiating \(De\,W=V\circ e\), applying the
second derivative symmetry, and taking traces after composing with
the derivative of the inverse chart.

`jacobianNormalizedChartTestCLM` divides a coordinate test by \(J\)
and uses the inverse chart to transport it to the ambient space.
The product derivative and the Jacobian identity show that this
transport intertwines the two negative divergence-corrected derivatives.
Precomposition gives the corresponding identity for distributions.
This is the pullback convention used in Nolan R. Wallach,
*Real Reductive Groups I*, §§8.A.3 and 8.3.7.
