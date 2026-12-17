# Tensoring a parabolic filtration by an inducing coefficient

Let $D$ be a `CoefficientFiltration` of a parabolic module $W$, and take a
zero Levi module $B$ with parameter $\nu$. The filtration `D.tensorLeft B ν`
on $C(B,\nu)\otimes W$, where $C$ denotes the normalized coefficient, has
the heights of $D$. Its projections are $1_B\otimes p_i$. For a layer
$C(E_i,\mu_i)$ the resulting layer is
$C(B\otimes E_i,\nu+\mu_i+\rho_P)$.

`realParabolicCoefficientLie_tensor` proves the normalization formula.
On the zero Levi it is the tensor Lie action. On the split component the
scalar is $(\nu+\rho_P)+(\mu_i+\rho_P)$, so one copy of $\rho_P$ remains
in the normalized parameter. Both nilradical actions vanish. These
directions span the complexified parabolic.

To justify the projection formulas on a filtration level, expand a tensor
in a basis of $B$. Each coordinate in $W$ is killed by all the lower
projections whenever the original tensor is killed by their extensions.
The proof uses `TensorProduct.equivFinsuppOfBasisLeft` for this finite sum,
so $B$ can be infinite-dimensional. Separation reduces to separation for
$D$, compact equivariance follows from the diagonal action, and the Lie
identity follows from the displayed layer formula and the Leibniz rule.
`tensorLeft_lift` lifts pure tensors using lifts for $D$ and extends to sums.
Thus surjectivity of projection from a level onto its layer is preserved.
