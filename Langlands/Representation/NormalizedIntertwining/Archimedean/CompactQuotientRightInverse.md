# A right inverse on each finite-dimensional compact multiplicity space

`exists_entire_lift_smul_of_surjective_at` chooses lifts of a basis of a
finite-dimensional target space at `s`. The images of these lifts at
parameter `t` form the columns of a matrix of entire functions. The
matrix is the identity at `s`. Cramer's rule expresses its determinant
times a fixed vector as a finite combination of its columns with entire
coefficients. The determinant is thus an entire scalar multiplier for
which the lifted vector has this finite expansion.

`exists_entire_lift_smul_of_compact_surjective_at` applies this
construction to intertwiners from a finite-dimensional representation
containing the given target vector. The compact actions on both
modules have finite-dimensional orbit spans and continuous scalar
matrix coefficients against all algebraic linear functionals. This
gives a continuous action on the finite-dimensional source subspace
spanned by the orbits of the chosen lifts. The target multiplicity
space is finite-dimensional by admissibility. Compact averaging gives
surjectivity on this space at `s`. Every linear functional on the
space extends to the space of linear maps, where it is a finite sum
of functionals of the values on basis vectors. Weak entireness of
the original family therefore gives the entireness needed for Cramer's
rule. Evaluating the resulting expansion at the coordinate vector of
the given target vector gives its lift.
