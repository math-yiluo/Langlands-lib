# Restricting a field frame to the Dieudonné lattice

`WittQuadratic.cmEvaluation` constructs `CrystalPeriod.QuadraticEvaluation` from a linear family of functionals on a rational Dieudonné module indexed by $J\otimes_{\mathbb Q} M$. The family must separate vectors on inputs $1\otimes m$ and intertwine multiplication by the chosen quadratic generator with the rationalization of the given integral operator.

Restrict each functional along $y\mapsto 1\otimes y$. Linearity gives the scalar rule for $J$. Writing a multiple of the generator as a product of pure tensors gives the generator identity by the formula for a base-changed linear map. The integral module is free, so flatness makes the restriction map on vectors injective and separation passes to the lattice.

`cmEvaluation_frobenius` specializes the rational Frobenius evaluation identity to these integral vectors. The Witt fraction field Frobenius fixes the coefficient $1$, so this yields the integral identity with the same field factor. Both constructions follow from scalar extension of the Dieudonné module.
