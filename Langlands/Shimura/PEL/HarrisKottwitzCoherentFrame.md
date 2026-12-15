# A Harris period frame from coherent finite duality

`CrystalPeriod.coefficientAlgebra` uses `VirtualWitt.unramified` to realize the prescribed unramified field inside the fraction field of the geometric Witt ring. Its image is exactly the fixed field of the prescribed Frobenius power by `coefficient_fixed` and `coefficient_descent`.

`coherentTupleFrame` supplies the coefficient and duality data for `tupleFrame`. It takes a finite Dieudonné source with coherent duality and a period basis for the tuple. It assumes the geometric and completed charts, unramifiedness, hyperspecial level, compatible base reduction and algebraicity of the geometric field over the prime field. The positive period endomorphism must commute with the action and pull the polarization back with the specified virtual multiplier.

The Weil isomorphism of towers provides duality. Applying `alternatingFrame_of_coherent` to the polarization numerator gives alternation, while `periodInteger_iff` identifies the integral scalars. The underlying Dieudonné realization of the coherent source agrees definitionally with that used in the period equation.
