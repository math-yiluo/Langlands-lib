# The two-block support polynomial in the common Levi model

`DiscretePairCommonLeviFibreStatement` is over a \(p\)-adic field with its
canonical topology. It assumes two positive blocks and inducing
representations that are irreducible quotients of the increasing segment
inductions of the respective block sizes. The two segments have the same
cuspidal rank, and the two complex determinant twists are arbitrary.

The geometric Jacquet module uses the parabolic of the reversed block shape.
The standard integral uses its conjugate by the inverse of the signed block
reversal. The inverse representative takes the first block scalar of the
reversed Levi to the corresponding scalar in the source Levi. This follows
from the unsigned block reversal and the centrality of the Tits sign in the
source Levi.

The block Jacquet comparison identifies the normalized product Levi action
with the Haar-normalized action on ambient coinvariants. Jacquet conjugation
then sends a class \([g]\) to the class of the right-translated section. It
intertwines the normalized actions because conjugation preserves the
corresponding Haar modulus. Thus `segmentPairFibreSupportPolynomial` of the
normalized Jacquet action of the reversed first block scalar transports to
the same polynomial of the normalized action of `reverseFirstBlockScalar`.

For each Jacquet class, this polynomial action gives a class with a
representative supported in the opposite radical orbit of the identity. The
proof translates the support from the first geometric orbit using
`cosetOrbit_reverse_eq_rightTranslate`. The result
relates a support-based proof of the denominator bound to the intertwining
integral in the simple-pole result of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.4(i), printed pp. 611–612.
