# The shifted compact weight on the derived Levi

`VoganThetaParabolic.nilradicalAd` restricts adjoint action of the complex
Levi to the ambient nilradical. Stability follows because the nilradical in
the parabolic is the kernel of the Lie projection. The Jacobi identity gives
the Lie homomorphism property. Its trace on the real derived Levi vanishes
since every commutator has trace zero and brackets span the derived algebra.

For the theta-stable parabolic constructed from Vogan character data,
`shiftedWeight_derived` verifies the derived-algebra condition in
`HasThetaStableData`. On a compact Cartan vector in the derived Levi,
`trace_nilradical` identifies the vanishing trace with twice the parabolic
half-sum. The original weight also vanishes. Indeed its real part is zero
on compact directions, and its imaginary part pairs the vector with the
grading generator under the invariant trace form. This generator commutes
with the Levi Lie algebra, so the pairing kills every bracket in the Levi.
Subtracting gives the claim for the shifted differential.
