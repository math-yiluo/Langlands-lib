# An inertia-fixed integral lift of a Frobenius fixed point

`equivariantFixedPointLiftWithInertia` chooses a lift of a fixed geometric point of the closed fibre of a smooth place model to the valuation ring in the algebraic closure of the finite-place completion. The corresponding power of geometric Frobenius and every inertia element fix this lift. The definition `frobeniusLiftOfInertiaFixedPoint` records its Frobenius equivariance.

The proof embeds the finite extension of the residue field in its algebraic closure. It uses `frobeniusFixedPointDescent` to descend the geometric point along this embedding and `exists_residueStabilizer_fixed_localPointLift` to lift the descended point. Frobenius to the indicated power and every inertia element stabilize the embedding. The residue of the lift is the original projected point composed with the inclusion of the closed fibre.
