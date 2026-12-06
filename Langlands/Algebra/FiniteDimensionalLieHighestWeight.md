# Highest-weight functionals from a regular integral element

`dualLieRepresentation` sends a Lie action to its contragredient on
the algebraic dual. In finite dimension, the annihilator of a stable
subspace of the dual is stable in the original representation. This
gives `isIrreducibleLieRepresentation_dual`.

For an element with integral adjoint eigenvalues and an abelian
zero-weight algebra, `IsHighestWeightFunctional` describes a nonzero
functional with a specified action of the zero-weight algebra and
vanishing on the images of positive adjoint eigenvectors.
`exists_highestWeightFunctional` first chooses an eigenvalue of maximal
real part in the contragredient action of the grading element. Lie's
theorem gives a joint eigenvector for the zero-weight algebra in that
eigenspace. The parabolic centre congruence then places the resulting
enveloping character in `characterFibre` over the scalar action of
the full centre.

`exists_equiv_of_matchingHighestWeightFunctionals` compares two simple
finite-dimensional modules. Matching functionals give matching
highest vectors of the dual representations in an ordered integral
adjoint eigenbasis. The highest-weight intertwiner on the duals then
gives an intertwiner on the original spaces by finite-dimensional
double duality.
