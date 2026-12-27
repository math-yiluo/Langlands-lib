# Residual dual cocycles in the standard matrix coordinates

`ResidualCocycle k n t` records a continuous map from the real Weil group into the standard matrix model of the connected dual group. Its image has compact closure in the general linear group. Multiplication is crossed by the diagram action `t` on the nonidentity coset of the complex Weil group. The definition comes from the dual group, continuity, cocycle and boundedness conditions of `GenericIntertwining.ClassicalAdjoint.Parameter` and `Parameter.Bounded`. It concerns a single factor before any embedding in a larger Levi, so there is no block support condition. The coset test is `w.parity = false` on the kernel.

The inputs to the conversions are the bounded sections of `TemperedParameter.Family`.

* `spCocycle` and `oddCocycle` use the full standard Weil image. The Galois action is trivial. The standard dual inclusions preserve the same antidiagonal Gram matrices as `ClassicalAdjoint.group`. `SplitBC.dualStatement` gives determinant one, including for the symplectic dual of odd special orthogonal. Continuity and boundedness come from the input parameter.
* `unitaryCocycle` takes the left coordinate of `UnitaryParameter.param` on the entire Weil group. `theta_matrix` identifies `UnitaryExtension.theta` with `ClassicalAdjoint.twistGroup .unitary`. In zero-based indexing the antidiagonal entries of $J$ are $(-1)^i$. The reversed indices sum to $N-1$, so $J^t=(-1)^{N-1}J$. This is the inverse used by the signed antidiagonal unit. The section's projection and `Unitary.mem_H` convert semidirect product multiplication into the stated cocycle identity. This works also in dimension zero.
* `trivialCocycle` is the constant identity matrix in the split rank-zero cases. In particular its degree is one for the symplectic group of rank zero and zero for both special orthogonal groups of rank zero.

These are conversions of representatives. They make no choice of a presentation of a tempered representation and use no classification theorem.
