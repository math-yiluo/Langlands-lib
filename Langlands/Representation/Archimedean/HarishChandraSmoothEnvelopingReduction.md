# Smooth filtered representatives near a split adjoint operator

Fix an element \(a\) whose conjugation difference has complementary range
and kernel. Let \(M\) be the subalgebra of the complexified Lie algebra
fixed by \(\operatorname{Ad}(a)\).
`complexAdjointDegreeReductionOperator` is the filtered twisted trace
reduction map with subalgebra \(M\) and twisting endomorphism
\(\operatorname{Ad}(g)\). It is written in fixed finite bases for its domain
and codomain. Its dependence on \(g\) is smooth by the affine operator
formula and smoothness of the derivative of conjugation.

The real range and kernel decomposition at \(a\) gives the spanning
condition after complexification. Thus the reduction map \(B(a)\)
is surjective. A linear right inverse \(S\) of \(B(a)\) gives a smooth
right inverse \(S(B(g)S)^{-1}\) on the open set where \(B(g)S\) is
invertible. The first component of a lift gives the desired smoothly
varying representative in \(U(M)\). In positive degree \(d\) the
difference is a twisted relation with second factor of degree at most
\(d-1\). Degree zero uses a constant scalar representative.

For Lie groups modeled on the normed vector space itself,
`exists_smooth_rightEnvelopingEvaluation_eq_of_adjointSplit` applies
this construction to right enveloping derivatives of invariant test
germs. Twisted cyclicity makes the difference of the two evaluations zero.
