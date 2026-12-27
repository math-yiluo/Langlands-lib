# Twisted classes at fixed characteristic polynomial

Let $G$ be an affine real algebraic group of finite type with automorphism $\tau$. Let $\rho:G\to\mathrm{GL}_n$ be an algebraic representation and $A\in\mathrm{GL}_n(\mathbb R)$ such that $\rho\circ\tau=\operatorname{Int}(A)\circ\rho$ as scheme morphisms. Suppose the trace form

$$
(X,Y)\longmapsto\operatorname{tr}(d\rho(X)d\rho(Y))
$$

has zero left radical on the real Lie algebra. The identity in the dual-number kernel is the zero tangent vector, so the nondegeneracy assumption in `RealMatrixFiberStatement` concludes $X=1$.

For each real polynomial $c$, the statement asserts that only finitely many distinct real twisted classes

$$
\{g^{-1}p\tau(g)\mid g\in G(\mathbb R)\}
$$

occur for $p$ with $\det(tI-\rho(p)A)=c(t)$. The intertwining relation makes this polynomial constant along each such class.

This criterion is motivated by the finite orbit support of parabolic induction in Arthur, *The local behaviour of weighted orbital integrals*, (6.6) and Corollary 6.2, pp. 255–256. The matrix finiteness theorem `matrixCharpolyFiniteConjugacy` supplies a finite list of ambient classes. Invariance of the trace of a product under simultaneous conjugation and the nondegeneracy hypothesis allow an infinitesimal variation to be projected back into the Lie algebra. Applying this to a particular radical slice also requires showing that its characteristic polynomial is fixed.
