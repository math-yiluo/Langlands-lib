# Idèle characters of determinant type

`ordinaryDeterminant` is the continuous homomorphism from the adelic
points of the rank-two general linear group scheme to the idèles obtained
from the matrix realization. It sends a rational point to the principal
idèle of its determinant. It sends a point in the image of any unipotent
group scheme to one. For the latter assertion, the proof identifies the
matrix determinant with the evaluation of the algebraic determinant
character and pulls this character back to the unipotent group, where all
algebraic characters are trivial.

`continuous_diagonalLevi` recovers continuity from the closed immersion
of the Levi and the continuous diagonal matrix map in the adelic Borel.
`diagonalLevi_rational` lifts a pair of principal idèles to a rational
Levi point by the same closed immersion, using the rational diagonal
matrix with the prescribed entries.

If the normalized inducing character factors through the determinant of
the Levi via an idèle character $\xi$, its restriction to
$\operatorname{diag}(a,1)$ recovers $\xi(a)$. Thus
`determinant_character_properties` gives continuity of the complex values
and triviality on the principal idèles. These facts allow the same twist
to be used on the ambient group and on the inducing section.
