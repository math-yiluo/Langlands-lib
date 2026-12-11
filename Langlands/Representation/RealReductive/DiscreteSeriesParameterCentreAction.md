# Scalar action from the compact Cartan formula

The identity Weyl term of the formula has differential \(\lambda-\rho_\lambda\).
Unitarity on the full group gives admissibility, and the central-character
theorem gives a scalar for each central element. Covariance of the regular
character under central translation expresses this same scalar on its
character values.

The proof uses the regular point at which the Weyl numerator is nonzero.
Every root character is trivial at a central element because its adjoint
action on the associated nonzero root space is trivial. All shifted Weyl
characters agree there by `compactCartanWeylCharacterCentre`. Translating the
formula thus leaves the root denominator fixed and multiplies the numerator
by the value of the identity Weyl character. Cancelling the nonzero numerator
and its sign identifies that value with the scalar from covariance.

The formula used here is that of Harish-Chandra, *Discrete Series for
Semisimple Lie Groups II*, §41, Theorem 16, printed p. 96.
