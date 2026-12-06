# Evaluation of fixed-level smooth Harris CM functions with coefficients

Write \(S_U\) for the fixed-level rational smooth functions and
\(W_{\mathbb C}=\mathbb C\otimes_K W\). At an adelic point \(x\),
`cmHarrisFullTensorEval` evaluates \(S_U\otimes_{\mathbb C}W_{\mathbb C}\)
in \(W_{\mathbb C}\). On a pure tensor \(f\otimes w\) it gives \(f(x)w\).
In the basis of \(W_{\mathbb C}\) extended from \(W\), the tensor is a
finite tuple of scalar functions. Evaluating each coordinate gives
the corresponding coordinate of the evaluation, so evaluation at all
adelic points determines the tensor.

Twisted evaluation at a real frame \(t\) and a finite adelic point \(g\)
acts on the value by the real coefficient representation at \(t\).
Left translation by a rational point leaves the function value
invariant and multiplies the twisted value by the rational coefficient
action. Right translation of \(g\) by a member of the level fixes the
value. For a finite transporter the tensor translated through
`fixedLevelTranslate` evaluates at the right-translated finite
argument.

The coordinate identification is the finite-product tensor
equivalence followed by the tensor right unit equivalence in each
coordinate. The translation laws follow from the pure-tensor formula
and the action comparison `cmHarrisCoefficientCoordinates_rational`.
