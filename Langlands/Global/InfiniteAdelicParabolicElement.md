# The parabolic element of the complexified archimedean Lie algebra

`exists_archimedeanParabolicElement` gives an element of the complex tangent
span of a maximal torus of a rational Levi subgroup. Its adjoint action has
integral spectrum, kernel equal to the Levi tangent span, and positive
eigenspace sum equal to the unipotent radical tangent span. Here each tangent
span is formed from curves in the image of the subgroup at the archimedean
adeles.

`leviCocharacterLieWeights` gives a central cocharacter of the Levi whose
zero and positive weight spaces in the algebraic Lie algebra are the
images of the Levi and radical differentials. This is the Lie algebra
grading of a dynamic parabolic in Milne, *Algebraic Groups* (2017),
Theorem 25.1. The central cocharacter factors through the chosen maximal
torus by `IsCentral.exists_factor_of_isMaximalTorus`. Naturality of
`complexifiedCocharacterTangent` then puts its tangent in the image of the
complexified torus differential.

The proof uses `range_extendLieHom_pointTangent` to identify the images
of the complexified differentials with the three curve tangent spans.
For the Levi and radical it also uses
`range_complexifiedPointTangent_eq_baseChange_realized` to identify
the same images with the complexified real realizations of the algebraic
differential images. The kernel and positive eigenspace comparisons of
`InfiniteAdelicComplexCocharacterGrading` then give the desired equalities
from the algebraic weight descriptions. That module also supplies
integrality of every eigenvalue.
