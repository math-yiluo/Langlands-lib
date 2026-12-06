# Evaluation covariance along the Harris positive directions

`HarrisPositiveCovarianceStatement` assumes a Lie action compatible with
orbit differentiation in a normed model. For the exponential of each real
positive split eigendirection, the evaluated orbit is assumed to transform
by the relative rank-one twist. The conclusion is that evaluation annihilates
the action of the entire complex Witt-positive Lie algebra.

This is the positive-direction calculation for the inducing covariance in
rank-one parabolic induction. `harrisPositiveExponential` gives trivial
relative twist on each of the requisite real exponentials. The proof
composes the assumed orbit derivative with continuous evaluation, then uses
uniqueness of the derivative of the resulting constant orbit.

For the passage to the complex algebra, each positive Witt matrix is written
as a sum of matrix units of positive split weight. Each of these units embeds
as an adjoint eigenvector for the actual complexified split generator. Its
real and imaginary tensor components have the same eigenvalue, since that
eigenvalue is real. Hence the complexification of real positive directions
spans the required Witt-positive matrices. The kernel of evaluation applied
to the Lie action contains this span.
