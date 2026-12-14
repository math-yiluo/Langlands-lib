# Smoothing a spherical projection at infinity

Let $P$ be the Hilbert closure of a cuspidal realization trivial on the split centre. Write $Q$ for the orthogonal projection in $P$ onto the vectors spherical at infinity and at the finite places outside $V$. Fix Haar measure at infinity and write $A$ for integration against the action there. For a smooth compactly supported kernel $\varphi$ at infinity, `kpLinearArchSquare` is

$$Q A(\operatorname{correlation}(\varphi)) Q.$$

This construction supplies an operator on the distinguished cuspidal space for a trace comparison. It is internal to the operator argument.

The infinite action is unitary by norm preservation, orbit continuity and the common Lipschitz bound in the vector variable. The integral intertwining formula and commutation of translations at distinct places imply that $A(\varphi)$ commutes with the finite translations. The correlation identity and self-adjointness of $Q$ identify the displayed operator with $B^*B$ for $B=A(\varphi)Q$. Both $B$ and $B^*B$ commute with the finite translations at places in $V$.

For every product $T$ of tests on $V$, `KPLinearSphericalTest` gives trace class of $TQ$. Thus $TB=A(\varphi)TQ$ and $TB^*B=TQ A(\operatorname{correlation}(\varphi))Q$ are trace class by the ideal property. If $Q$ is nonzero, choose a vector $x$ with $Qx\ne0$. Smooth kernels detect nonzero vectors by `ArchimedeanUnitary.exists_integrated_ne_zero`, so some $\varphi$ has $Bx\ne0$. Applying `exists_kpFiniteTestProduct_trace_ne_zero` to this $B$ produces a product $T$ with nonzero trace of $TB^*B$.
