# Specializing from an integral lift of a Frobenius fixed point

`equivariantFixedPointLift` chooses a lift of a fixed geometric point of the closed fibre of a smooth place model to the valuation ring in the algebraic closure of the finite-place completion. The lift is fixed by the geometric local Frobenius to the same power.

The proof embeds the finite extension of the residue field in its algebraic closure. It uses `frobeniusFixedPointDescent` to descend the geometric point along this embedding and `exists_equivariant_localPointLift` to lift the descended point. The residue of the lift is the original projected point composed with the inclusion of the closed fibre.
