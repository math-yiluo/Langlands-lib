# Transport of virtual frames

Write $S$ for the rational Dieudonné module of the underlying abelian tower and $Q$ for the Witt fraction field. For the chosen comparison $i$ and rational form $\mu$, `VirtualDatum.frameOperator` is the linear map $T_\mu:S^*\to S$ obtained by following the rational Weil lift with contravariant pull along $\mu$.

The transport lemma retains the given realization, scalar embedding and period. Suppose $u$ is a $Q$-linear automorphism of $S$ commuting with the action, Frobenius and the descent endomorphism. Suppose also that for each intrinsic comparison and each functional $\varphi$ one has

$$
u T_\nu(\varphi\circ u) = c T_\mu(\varphi)
$$

for a fixed unit $c$ of $Q$. Then `IsVirtualFrame.transport` carries a frame for $\mu$ to one for $\nu$ by replacing $\eta(x)$ with $\eta(x)\circ u$ and multiplying the pairing factor by $c$.

The dual automorphism preserves injectivity and the spanning property. The three commutations transport the action and the two Frobenius identities. In the pairing identity, the old integral witness represents a scalar multiple of the corresponding rational functional, as can be checked on pure tensors. Cancelling its denominator gives the rational pairing identity. Apply `exists_scaled_dual` to the new functional and insert its denominator back into the transported identity. This recovers exactly the integral witnesses required by `IsVirtualFrame`.
