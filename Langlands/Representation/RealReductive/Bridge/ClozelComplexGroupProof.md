# Realizing the complex group and its twist

`clozelComplexGroup` proves `ClozelComplexGroupStatement`. As in `glComplex`,
use the identity inclusion, no polynomial equations, and the whole unit group
as hull. On the one-factor product the dagger is `piConjTranspose`, positive
by `piConjTranspose_isPositive`. By `signatureAdjoint_self_apply` this is the
compact involution. Reversing the product in the equation for mutually inverse
units identifies the maximal compact with its unitary subgroup.

For `k` in this subgroup, `k⁻¹` is also unitary. Applying the anti-involution
`σ` to its unitary equation and commuting `σ` with star by `signatureForm_star`
shows `θ(k) = σ(k⁻¹)` is unitary. The exponential of every real scalar multiple
of every matrix is a unit, so all matrices lie in the real Lie algebra.
Restrict `-σ` to that algebra and extend scalars to obtain the prescribed
complex-linear map. These data implement the compact stability and tangent
formula for the twist used in the Lefschetz construction of Clozel–Labesse
(1999), Appendix A, printed p. 120.
