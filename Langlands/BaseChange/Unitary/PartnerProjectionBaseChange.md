# Partner projection on test schemes

For a coefficient projection `P` and an algebra `S` over the ground ring `R`, `P.evaluate S` acts on the selected tensor factor by applying the projection to the right tensorand and multiplying in `S`. The exchanged idempotent becomes its tensor with one. To verify the scalar identity over `S`, use `Algebra.TensorProduct.piRight` and tensor induction. For a pure tensor the balancing relation moves the projected scalar to the coefficient factor, where the original scalar identity applies.

`splitPoints` composes `AdjointPattern.matrixPoints` with the exchange equivalence over the global sections of the test scheme. The resulting coordinates are a unit of the selected matrix support algebra and a scalar unit. Pullback acts on every matrix entry and the scalar by the map of global sections. The entry calculation follows by tensor induction and `piBaseChangeEquiv_tmul_apply`.

`mem_diagonal`, `mem_upper` and `mem_unitriangular` express membership in the respective subgroup images using the selected coordinates alone. These follow from the corresponding full matrix tests in `BlockSimilitudePoints` and the reconstruction criteria in `AdjointPatternSplitting`. The ambient block support accounts for entries above the diagonal outside the allowed blocks. Inclusion into a larger support leaves the projected entries and scalar unchanged.
