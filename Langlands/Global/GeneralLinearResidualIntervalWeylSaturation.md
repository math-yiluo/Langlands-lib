# Saturating an interval Weyl sum

The internal scalar for a permutation is the product over its inversions
within each interval of the shifted completed pair ratios at the reversed
coordinate differences. A permutation that fails to preserve the order of
an interval inverts two consecutive positions. Their difference in that order
is \(-1\). Under the self-pair pole profile, functional equation and right
half-plane hypotheses, the completed ratio is zero at this difference. The
product therefore vanishes on the aligned interval plane.

Right multiplication by a subgroup of permutations preserving the inducing
labels enlarges a finite set of matching Weyl permutations to a set stable
under that subgroup. `sum_saturateIntervalWeylSupport_eq` shows that the
enlarged sum restricts to the original one when each added term has the
vanishing internal factor. The remaining factors in this equality are
defined on the interval plane.

These are the permutation and scalar steps in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §III.1, pp. 650–651, and §III.2,
pp. 654–655 (`moeglin-waldspurger-1989-residual-spectrum`). The
analytic identity between the actual Weyl terms and products of operators
and completed scalars is an input to using the sum identity.
