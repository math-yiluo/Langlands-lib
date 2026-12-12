# Quotient coordinates on the positive real scalars

The coordinatewise real logarithm converts multiplication into addition.
Subtracting its mean kills the positive scalar diagonal and identifies the
diagonal quotient with the sum-zero hyperplane. Exponentiating any vector
in the hyperplane gives a preimage under `similitudeScalarLog`.

Given a real basis of the hyperplane, `similitudeScalarTorus` takes the basis
coordinates of the centered logarithm and applies the period-one circle
exponential. This is a continuous surjective homomorphism. The equation
`Circle.exp_eq_one` shows that a point in its kernel has centered logarithm
in the integer span of the basis. In particular its scalar coordinates
are the exponential of an integral combination of basis vectors times a
common positive real scalar.

The construction realizes the scalar quotient used in the real test
setting of Labesse, *Fonctions élémentaires et lemme fondamental pour le
changement de base stable*, Duke Math. J. 61 (1990), § 6, pp. 528–529.
