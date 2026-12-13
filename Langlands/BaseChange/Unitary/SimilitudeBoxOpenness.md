# From local openness of twisted conjugation to open boxes

`SimilitudeConjugationOpen` expresses local surjectivity near the identity
parameters for twisted conjugation of the centralizer translate through a point.
The condition uses a preimage on the centralizer to specify the allowed set
of points on this translate.

`SimilitudeFibrePatch.isOpen_box` applies the condition pointwise. Since the
stabilizer is constant along each section, multiplying by a small stabilizer
element corresponds under the patch isomorphism to a small translation in the
open parameter set. To obtain openness at the conjugate by any member of the
open set of conjugators, first translate that set back to the identity and then
pull the resulting neighbourhood back by twisted conjugation by the inverse.
