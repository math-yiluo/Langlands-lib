# The differential of the group adjoint action

For a real Lie group in a boundaryless model with complete model space, the derivative
of tangent conjugation at the identity is the Lie algebra adjoint action. The theorem
`hasFDerivAt_groupTangentConjugation_in_chart` gives the derivative using the extended
chart at the identity and the operator norm on continuous endomorphisms of the model
space. Its value at a tangent vector \(X\) is `continuousLieAdjoint I X`, whose action on
\(Y\) is \([X,Y]\) by `continuousLieAdjoint_apply`.
The theorem `hasDerivAt_groupTangentConjugation` gives the corresponding derivative for
any curve through the identity with initial chart velocity \(X\).

Let \(c\) be the extended chart at the identity, \(o=c(1)\), and
\(m(x,y)=c(c^{-1}(x)c^{-1}(y))\) near \((o,o)\). Write
\(L(x)=D_2m(x,o)\) and \(R(x)=D_1m(o,x)\). Differentiating right translation by \(g\)
after conjugation by \(g\) gives left translation by \(g\). In the chart this reads
\(R(c(g))\operatorname{Ad}(g)=L(c(g))\). Both partial derivatives are the identity at
\(o\), so near \(o\) the adjoint action is given by the differentiable operator-valued
map \(R^{-1}L\). Differentiating the product identity gives \(DL(o)-DR(o)\).

The pullback of a left-invariant field of \(Y\) to the chart agrees locally with
\(x\mapsto L(x)Y\). Mathlib's chart definition of the vector-field Lie bracket therefore
reads \([X,Y]=(DL(o)X)Y-(DL(o)Y)X\). The symmetry of the second Fréchet derivative
of \(m\) gives \((DL(o)Y)X=(DR(o)X)Y\) by evaluating it on \((Y,0)\) and
\((0,X)\). The derivative of the group adjoint action thus acts by the bracket.
