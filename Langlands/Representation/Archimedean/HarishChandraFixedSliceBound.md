# The discriminant bound in exponential slice coordinates

`HasLocalRegularDiscriminantBound I Θ a` asks for a real constant bounding
$|D(g)|^{1/2}\|\Theta(g)\|$ on all regular points of some neighborhood of
$a$. Here $D(g)$ is the coefficient of the shifted adjoint characteristic
polynomial at the generalized fixed dimension. This is the normalization
needed to apply the Lie algebra extension estimate to an exponential slice.

## Regular Lie algebra points

The adjoint characteristic polynomial at a real vector changes by scalar
extension under complexification. Injectivity on coefficients preserves its
least nonzero exponent. Such an exponent is at least the rank over each
field. Evaluating at the given real regular vector and at a real vector
regular in the complexification (from `dense_isRegular_one_tmul`) compares
the two ranks in both directions. Thus real regularity implies complex
regularity.

For a Lie algebra with central radical, pass to its derived summand. Its
complexification has nondegenerate Killing form and the regular vector
belongs to its Engel Cartan subalgebra. The complex adjoint action is
semisimple, hence so is the real action on the derived summand. Adjoining
the center gives a kernel complementary to the range and of dimension
equal to the rank of the full algebra.

## Transfer of the estimate

`fixedSliceRegularDensity` restricts the group function to the translated
centralizer exponential, multiplies by a complex constant and the slice
half-density, and sets it to zero off the Lie algebra regular locus. It is
measurable for measurable input by openness of this locus and continuity
of the coordinate maps and half-density.

For a group of Harish-Chandra class and a point where the fixed and orbit
spaces are complementary, regularity near the slice origin corresponds to
regularity in the fixed Lie algebra. The kernel calculation above permits
the normalized coefficient formula of `HarishChandraExponentialSliceDiscriminant`
at each such regular point. Taking square roots converts the group bound
into a bound for the weighted slice function times the square root of the
Lie algebra discriminant. The bound acquires the norm of the constant and
the square root of a fixed absolute change-of-coordinates determinant.
