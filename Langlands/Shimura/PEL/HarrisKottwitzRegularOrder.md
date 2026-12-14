# Correcting a regular lattice identification

`regularOrder Λ` is the algebra of right multipliers carrying $\Lambda$ into itself. If $\Lambda$ is finite over a Noetherian base $R$ and spans the ambient algebra over a field $k$, the order is a finite $R$-module. Right multiplication embeds it linearly into the module of endomorphisms of $\Lambda$, since two multiplications that agree on a spanning set agree at $1$.

Suppose $R$ is also a compact Hausdorff local ring and $\sigma$ is the right adjoint involution. Using `integralAdjoint` to restrict scalars, assume the right order contains a `CentralTraceOne` for $\sigma$. A self-adjoint unit stabilizing the lattice has its inverse in the order as well. `CentralTraceOne.normalize` gives a correcting unit and its inverse in this same order. This proves `regularOrder_normalization`.

For a finite-dimensional algebra, `regularOrderIsometry` applies `rightLatticeIsometryOfNormalization` to this calculation. Its inputs include two nondegenerate alternating forms with the same left adjoint involution, self-duality of the respective lattices, and an initial right multiplication identifying the lattices. It returns a right multiplication that also identifies the forms.
