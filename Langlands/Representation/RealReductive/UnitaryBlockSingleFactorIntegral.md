# A block orbital integral supported in one angular factor

`unitarySingleBlockMatrix` inserts a matrix in a prescribed block. Evaluation
in that block is a left inverse, so the insertion is an injective linear map
from a finite-dimensional real vector space. Its closed embedding property
preserves compact support under restriction of a test. Linearity gives
smoothness of the restriction.

If all other angular blocks vanish, their conjugates remain zero. The
integrand in the product coordinates of `UnitaryProductBlockFactors` then
factors through projection onto the single active group. The pushforward of
the product measure along this projection is the factor measure multiplied
by the product of the other total masses. Changing variables by the
projection and scaling the Bochner integral gives the formula.
