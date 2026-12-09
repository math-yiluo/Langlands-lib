# Local conjugacy coordinates for a rescaled adjoint action

Let \(G\) be a subgroup of the units of a finite-dimensional normed real algebra with exponential Lie algebra \(\mathfrak g\). Fix \(g\in G\), a family \(a_t\in G\), and a real parameter \(q(t)\). Let \(L,R\colon\mathbb R\times\mathfrak g\to\mathfrak g\) be \(C^1\) and vanish at \((0,0)\), with derivatives \((s,X)\mapsto L_0 X\) and \((s,X)\mapsto R_0 X\) there. Suppose a continuous linear map \(D\) satisfies \(\operatorname{Ad}(g^{-1}) L_0+D-R_0=1\), and that \(\operatorname{Ad}(a_t)L(q(t),X)=R(q(t),X)\) for every \(t\) and \(X\).

`contractedConjugationCoordinates` gives an open partial homeomorphism \((s,X)\mapsto(s,x)\) around \((0,0)\) with target containing \((0,g)\). When \(s=q(t)\), the element \(a_t x\) is conjugate to \(a_t g\exp(DX)\).

The proof uses \(x=\exp(L(s,X))g\exp(DX)\exp(-R(s,X))\). After left translation by \(g^{-1}\), this is a product of three exponentials based at the identity. Its derivative is the sum \(\operatorname{Ad}(g^{-1})L_0+D-R_0\) in the Lie variable, and it vanishes in the parameter direction. The result `parametricExponentialCoordinates` supplies the local homeomorphism. The adjoint relation gives \(a_t\exp(L)=\exp(R)a_t\) at \(s=q(t)\), so conjugation by \(\exp(R)\) yields the claimed identity.
