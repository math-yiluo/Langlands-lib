# Finite interpolation preserving orbital rows

In *A stable trace formula III*, §5, Corollary 5.2, pp. 71–73, Arthur removes local restrictions after decomposing the test functions into components. The unstable case also requires control of vanishing under stable orbital integrals. The following auxiliary linear algebra supplies a way of making local decompositions for `RowElimination` when only the **sum** of the products is known to be unstable. The trace criterion is a derived sufficient condition.

## Interpolation

Let $E$ be any complex vector space. A pair $(\varphi,y)\in D\subset E^*\times E$ acts by $x\mapsto\varphi(x)y$. For a linear endomorphism $e$ of $E$, `Interpolation.Criterion D e` means that $eL$ is nilpotent whenever $L$ is linear and $\varphi(Ly)=0$ on $D$.

`Criterion.interpolate` proves that for any finite family $(x_i)_{i\in I}$ the family $(e x_i)_i$ belongs to the span of $(\varphi(x_i)y)_i$ for $(\varphi,y)\in D$. If this fails, separate these families by a linear functional $\psi$ on $E^I$ vanishing on the span. Define $U:\mathbb C^I\to E$ by summing the coordinates against $x_i$, and $V:E\to\mathbb C^I$ by taking the $i$-th coordinate of $V y$ to be $\psi$ applied to $y$ in slot $i$ alone. Then

$$\varphi(UV y)=\psi((\varphi(x_i)y)_i)=0\qquad ((\varphi,y)\in D).$$

Hence $eUV$ is nilpotent. So is $VeU$, since $(VeU)^{n+1}=V(eUV)^n eU$. In the standard basis its trace is $\psi((e x_i)_i)$, contradicting separation. Only the coordinate space on which this trace is taken needs finite dimension.

## Local expansions

`replacementPairs` collects the coefficient and output pairs whose output lies in an allowed subspace on which the orbital rows and product constraints are preserved in the sense of `LocalExpansion`. In particular the subspace may be a parabolic component or any subspace of the local kernel $K$.

`localExpansion_of_criterion` assumes a family of operators $e_b$ satisfying the criterion for these pairs. On each finite list of allowed factors a finite sum of the $e_b$ must agree with the identity. Interpolation puts that list in the span of the replacement families. The proof takes a finite linear combination, absorbs each scalar into the output vector in its witnessing subspace, and reindexes by a finite ordinal. This proves the expansion required in `RowElimination`. The result assumes the criterion and the decomposition of the identity. It makes no assertion that particular Hecke spaces satisfy these hypotheses.
