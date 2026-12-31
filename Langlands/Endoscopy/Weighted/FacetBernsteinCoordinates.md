# Coordinates from evaluations on parabolic cells

These are elementary linear algebra lemmas for the finite Weyl vectors in the realization of `FacetHeckeRealization`. They work over a commutative coefficient ring. In the application the ring is a group algebra of heights, so vector space dimension alone would not settle freeness.

Suppose a linear map to functions annihilates a submodule and the classes of vectors $T_i$ span the quotient. If the image of $T_i$ takes the value $\delta_{ij}$ at $\sigma_j$, evaluation of any finitely supported sum reads off the corresponding coefficient. Every quotient class has such a sum by spanning. Consequently the coefficients are unique and vanishing of the function forces the original class to be zero. This proves `kernel_and_coordinates`.

For `range_and_sum` the points $\sigma_j$ represent cells $P\sigma_j K$ covering the group. Right invariance and the left transformation rule imply that equality at the representatives gives equality everywhere. There are only finitely many representatives, so the values of a section supply a finitely supported coefficient vector. The sum of all the basis images gives the section with value one at every representative. Finally `bernsteinForm_eq_eval` identifies the defining identity coefficient in the Bernstein quotient with evaluation at one.
