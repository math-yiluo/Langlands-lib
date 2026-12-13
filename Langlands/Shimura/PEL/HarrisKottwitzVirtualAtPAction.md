# The commutant action at the prime of reduction

Let $F$ be a commutative rational algebra acting by rational endomorphisms of the abelian scheme. On its rational Dieudonné module $S$, the contravariant pull gives a ring homomorphism `pullAction` because the factors of a product in $F$ can be reversed. Extend it to `localPullAction` on $\mathbf Q_p\otimes_{\mathbf Q}F$ using the canonical inclusion $j$ of $\mathbf Q_p$ into the Witt fraction field. Write $R(z)$ for the resulting linear endomorphism. It commutes with the pull of every endomorphism commuting with the given action. It also commutes with Frobenius, since the integral realization intertwines Frobenius and the coefficients from $j$ are Frobenius fixed. Both proofs reduce to pure tensors.

Suppose $\sigma$ is an algebra endomorphism acting by adjoints for a rational form $\lambda$ in the sense that the change by $\sigma(b)$ equals postcomposition with the dual of $b$. Write $T$ for `frameOperator` of $\lambda$, and $T_b$ for the operator of its change by $b$. For a comparison satisfying `IsWeilDual`, rational Weil naturality gives

$$
T(\varphi\circ R(z))=R((1\otimes\sigma)z)T(\varphi).
$$

This is `localPullAction_adjoint`. It follows on pure tensors by pulling the adjoint equality through the realization, then extends by additivity. Since $T_b=R(1\otimes b)T$, the local norm equation

$$
1\otimes b'= a\cdot ((1\otimes b)((1\otimes\sigma)z)z)
$$

gives `localPullAction_norm`, namely $T_{b'}(\varphi)=j(a) R(z)T_b(\varphi\circ R(z))$. This is the operator identity used for the change of virtual frame.
