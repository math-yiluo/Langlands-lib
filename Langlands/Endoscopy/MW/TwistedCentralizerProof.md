# Proof of reductivity of the connected twisted centralizer

`Langlands.Endoscopy.MW.twistedMatrixCentralizer` proves
[`TwistedCentralizerStatement`](TwistedCentralizer.md). It adapts the argument of
`Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof.semisimpleCentralizer`.
The action on the ambient Lie algebra only requires the conjugation
inclusion $sHs^{-1}\subseteq H$.

First suppose $cCc^{-1}=J$ is stable under conjugate transpose. For a
normal subgroup $M$ of $C$ consisting of unipotents, conjugation by $c$
transports normality and nilpotence of each $g-1$. The action of $J$ has
stable complements by orthogonal complementation. The result
`eq_one_of_unipotent_normalized` therefore makes every element of
$cMc^{-1}$ trivial. Taking $c=1$ proves the first assertion.

For the centralizer assertion, `finite_replacement` uses
`exists_finiteOrder_replacement` to choose $d_0$ of finite order. Its
conjugation operator is a linear combination of powers of that of $s$,
and every matrix commuting with $d_0$ commutes with $s$. Conversely, if $X$ commutes with $s$, all the powers of conjugation
fix $X$. Thus $\operatorname{Ad}(d_0)X=\lambda X$ for the sum $\lambda$ of
the coefficients. Taking $X=I$ gives $\lambda I=I$. Multiplying this
identity by $X$ shows that $d_0$ commutes with $X$. The Lie algebra of $H$ is complex and stable under conjugation
by $s$, hence also by $d_0$. Connectedness then gives stability of $H$
under conjugation by $d_0$.

In `common_coordinates`, Mostow's theorem first makes $H$ self-adjoint.
The finite-order normalizer in these coordinates becomes unitary by a
further change of basis normalizing the new group. Write $c$ for the
combined transformation. The centralizer $Z$ of $csc^{-1}$ in $cHc^{-1}$
is the same as that of the unitary replacement $d=cd_0c^{-1}$.
If $g\in Z$, then $g^*$ commutes with $d^*=d^{-1}$ and hence with $d$.
As $cHc^{-1}$ is self-adjoint, this gives $g^*\in Z$. The intersection
of $cHc^{-1}$ with the matrix centralizer is polynomially defined.

The identity component of this self-adjoint algebraic subgroup is again
polynomially defined and self-adjoint by `isPolynomiallyDefined_identityComponent`
and `star_mem_identityComponent`. The conjugating homeomorphism
carries $C$ to that component. Transporting the polynomial equations back
proves algebraicity, and the initial argument excludes normal unipotent
subgroups. The same $c$ witnesses both self-adjointness assertions.
