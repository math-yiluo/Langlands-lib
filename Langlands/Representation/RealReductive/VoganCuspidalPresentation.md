# A derived presentation from cuspidal data

`CuspidalPresentation` records the compact Cartan, the theta-stable parabolic
and the one-dimensional coefficient of `IsCompactCartanInduction` inside the
canonical zero Levi. It retains the ambient identifications in
`IsCompactFactorStandardModule`, including the pullbacks of the character and
weight. In particular the compact twist and the shifted differential on the
line are part of the data.

For `HasCuspidalData` and an admissible inducing action,
`HasCuspidalData.exists_presentation` gives such a presentation for which the
Harish-Chandra module of normalized induction is a derived right adjoint
value. The map is `cuspidalMap` of the indicated theta-stable parabolic,
the degree is its cohomological induction degree and the coefficient is
`cuspidalInput` for the specified line and exponent.

The proof first transfers the compact factor model between two realizations
of the same subgroup in the ambient algebra. After substitution of the common
embedding and involution, the Lie algebra, compact group and first derivative
use identical data. Induction on lists gives equality of iterated derivatives,
hence equality of smooth compact-finite subspaces. Writing the model condition
on an explicit subspace allows this equality to transport the condition. The
Cartan and parabolic are rebuilt with their original Lie subalgebras and Levi
data. This argument allows different choices of hull and defining equations.

Applying the transfer to `zeroLeviRealization` and unpacking the compact
factor standard module now gives the presentation. The derived property
follows from `cuspidal_derived_of_model`. This is an internal reformulation
of the compact factor in the cuspidal data and the induction in stages
comparison.
