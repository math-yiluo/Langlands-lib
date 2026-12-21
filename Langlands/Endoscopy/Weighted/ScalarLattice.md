# Integral generators of the extended Lie lattice

Write $F\subset K$ for an extension of valued fields, with compatible maps
on the valuation rings. Let $B$ be an integral model of an affine group $G$
over $F$. `LocalModel.rationalExtension` sends a rational tangent vector to
the point of $G_K$ obtained by changing its dual number coefficients.
`rationalExtension_coefficients` identifies further extension with direct
coefficient change by naturality of `Lie.kernelBaseChangeLinearEquiv`.
`rationalExtension_mem` applies `IntegralModel.baseChange_mem_lieLattice`
to see that integral vectors remain integral.

When $B$ is smooth, `induction_baseChange` gives a generating set for the
entire new lattice. To prove a property stable under addition on that lattice,
it suffices to prove it for integral scalar multiples of extended vectors of
the original lattice. Indeed, a vector in the new lattice lifts to the Lie
module of the extended model. The equivalence
`Lie.smoothKernelScalarExtension` followed by the inverse kernel comparison
writes this module as the extension of the original Lie module along the
map of valuation rings. By tensor product induction one needs only the
formula on pure tensors and additivity. On a pure tensor the formula follows
from `IntegralModel.lieMap_baseChange` and the definition of the scalar action
on the generic Lie algebra.
