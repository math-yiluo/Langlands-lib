# The ambient adjoint coefficients on a subgroup

`MotionIntegral.act` is the adjoint action on the ambient Lie algebra after
postcomposition with a group scheme homomorphism over a field $F$, with
an affine target over $F$. It sends geometric points over the separable
closure to linear endomorphisms of the target Lie algebra over that closure.
`Regular` means equality on all rational points with evaluation of a global
regular function. For a map of the groups of two charts over the same framed
local field, and each ambient Lie vector and linear form,
`regular_act` shows that the corresponding coefficient is a regular function
of the section of the subgroup over the separable closure. The proof uses
finite coordinates for the adjoint representation, the entry functions of
the general linear group, and the naturality of adjoint action under base
change. In these coordinates applying a linear form to a matrix times a
vector is a finite linear combination of matrix entries.

Two consequences are used for lattice comparisons.

* `zero_of_product` uses a diagonal entry of the inverse action as a test.
  This entry is one at the identity. If its product with another entry
  vanishes on all points, the product is zero in the coordinate ring by
  density. The connected smooth group is integral, so the other entry
  vanishes identically. This uses the same density and integrality argument
  as `MatrixRepresentation.eval_eq_zero_of_finiteIndex`.
* `bounded_act` applies `IntegralModel.exists_valuation_bound` to a regular
  coefficient on the subgroup. The model used for the bound belongs to
  the subgroup alone.
