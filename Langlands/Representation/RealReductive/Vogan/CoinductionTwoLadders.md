# Two reflected ladders in a right adjoint value

`TwoLadders.Simple` is an algebraic irreducibility criterion modeled on the compact Cartan of $GL_2(\mathbb R)$. Let $X$ be a nonzero right adjoint value for restriction along $i$, with a one-dimensional coefficient space. Write $f$ for the counit followed by an identification of the coefficient with $\mathbb C$. The ambient pair is compatible. Its Lie algebra is spanned by $H,E,F,Z$, with $H$ in the complex compact algebra and
$$
[F,H]=2F,\qquad [F,E]=-H,\qquad [F,Z]=0.
$$
Suppose $fH=mf$, $fE=0$, $fZ=zf$ with $m$ a positive integer. The image of the compact group under $i$ preserves the line of $F$ under the adjoint action. This image and its right translate by an element $s$ sending $H$ to $-H$ cover the ambient compact group. Then $X$ is irreducible.

The proof uses only the right adjoint property, the pair axioms, and `locallyFiniteCoordinates`. First `ModuleRep.IsRightAdjointValue.detects` shows that the counit cannot vanish on a nonzero stable subspace, since inclusion and zero would lift the same map. Set $u_n=fF^n$. Commuting $F$ past the generators gives
$$
u_nH=(m+2n)u_n,\qquad u_{n+1}E=-(n+1)(m+n)u_n,\qquad u_nZ=zu_n.
$$
The common kernel of all compact translates of the $u_n$ is stable by these formulas and covariance, so it vanishes. The coset hypothesis, the transformation rule for $F$, and equivariance of the counit show that $u_n$ and $u_n\rho(s)$ alone separate points.

The two families have distinct weights $\pm(m+2n)$. The action of $H$ preserves each finite-dimensional compact orbit span by differentiation and the tangent spanning property. Every nonzero stable subspace has a nonzero $f$-coordinate. The formula for $u_{n+1}E$ then gives a nonzero projection onto each successive coordinate, and translation by $s^{-1}$ gives the reflected family. Interpolation now gives the whole space. The criterion assumes nonvanishing of the module.
