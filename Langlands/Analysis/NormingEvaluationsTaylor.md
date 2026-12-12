# Fréchet differentiation from norming evaluations

`hasFDerivAt_of_norming_evaluations` proves a Fréchet derivative in a normed
space from derivatives after continuous linear evaluations. The
evaluations must control the target norm by a fixed multiple of any common
bound on their values. The derivative of each evaluated function must
agree with the evaluation of the proposed derivative. Locally the
evaluated second directional derivatives must have a common bound
proportional to the squared norm of the direction.

The proof applies the mean-value estimate twice along the segment from
the base point to a nearby point. This gives a quadratic bound on every
evaluated first-order remainder. The norming inequality supplies the
same order of bound in the target norm, and division by the displacement
gives the limit required for Fréchet differentiability.
