# The square-class Gauss operator on an exceptional inducing representation

`kpQuadraticGauss_finrank_le_one` proves the algebraic rank estimate for the
weighted sum of the diagonal factors of the GL₂ simple intertwining integral.
It is a local calculation for the double cover, derived from the genuine
inducing action and the coroot lift formulas. It does not evaluate the integral.

Write $\rho$ for the torus representation attached to the exceptional datum,
$\varepsilon$ for the faithful coefficient character, and $H$ for either Hilbert
symbol convention. The weight $G$ is assumed to satisfy
\[
G(1)=1,\qquad G(ab)=G(a)G(b)\varepsilon(H(a,b)),\qquad
G(ay^2)=G(a)/|y|.
\]
For any representatives $a_q$ of the finite square-class group the result bounds
by one the complex `finrank` of the range of
\[
\sum_q G(a_q)\rho(\gamma_{a_q^{-1}}).
\]
Here $\gamma_t$ is `kpSimpleGaussTorus` for a fixed lift of the simple swap.

## Proof

With $L(a)=\gamma_1^{-1}\gamma_{a^{-1}}$, set $W(a)=G(a)\rho(L(a))$.
The inverse Hilbert factor in `QuadraticGauss.lift_mul` cancels the Hilbert
factor in the product law by genuineness. Thus $W$ is multiplicative.
The root power character at the negative simple root is the inverse of the
positive one by `kpRootPowerCharacter_swap`. Exceptionality and
`representation_kpSimpleGaussTorus_pow_mul` at $y^{-1}$ give
$\rho(\gamma_{y^{-2}})=|y|\rho(\gamma_1)$. Hence $W(y^2)=1$.

The hypotheses of `QuadraticGauss.average` now follow from the Hilbert symbol
and the torus action. For an element $b$ with coordinate ratio $r=b_1/b_0$,
if $H(r,a)=1$ for every $a$, then `forall_eq_one_iff_of_hilbert` makes $r$ a
square. By `QuadraticGauss.central_mul_lift`, $b$ is a central translate of a
coroot lift, so $\rho(b)$ is proportional to a $W(a)$ since $G$ is nowhere zero.
Otherwise skew symmetry gives $H(a,r)\ne1$ for some $a$ and
`QuadraticGauss.commutator_lift` shows that $W(a)$ commutes with $\rho(b)$ up
to the nontrivial scalar $\varepsilon(H(a,r))$. The representation is
irreducible by `isIrreducible_torusRepresentation`. Postcomposing the sum of
$W(a_q)$ with $\rho(\gamma_1)$ recovers exactly the operator in the assertion.
