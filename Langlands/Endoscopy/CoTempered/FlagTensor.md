# Tensor projections on the middle flag

This is the tensor calculation for the long images of AGIKMS, Theorem 6.5.1, p. 114. `TensorQuotient` fixes two projections $q:V\to X$ and $p:T\to Y$. It uses coordinates on the induction inside the maximal Levi, coordinates on the maximal inducing space, and the four actions pulled back to the Levi. Pure tensors transform factorwise and the two projections intertwine their respective actions.

`projection` transports $q\otimes p$ through the two coordinate systems. Tensor induction proves equivariance, and surjectivity follows from surjectivity of the factors. `quotient` induces this map to the ambient group. Its value at $x$ in the maximal coordinates is $q\otimes p$ applied to the normalized slice at $x$.

`PureTest` concerns only the value at one of the given long operator on sections whose slice at one is a pure tensor, including zero. To handle a sum of tensors, `evaluation` lifts the first summand to a section using surjectivity of the slice, subtracts it from the original section, and uses linearity on the two pieces. Thus the formula holds on every section. `image` now uses descent through the induced quotient and separation by Levi translates to construct the inclusion, its compact formula and the factorization.

For the translated middle induction, `change` uses a GL equivalence $U$ at zero. The GL actions are assumed intertwined by $U$ and the two residual actions are assumed equal. The induced identification `middle` consequently acts by $U\otimes 1$ on every slice. This proves the slice formula with the same projections used in the quotient. The representations, factor projections, coordinate actions and the evaluation test must still be realized in an application.
