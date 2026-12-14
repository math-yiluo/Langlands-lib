# Level scalars and integrated actions

For an open compact subgroup $K$, `rationalTest` is the complex-valued test
function of a rational level Hecke element $a$. It has no volume factor.
For a smooth complex representation and any Haar measure,
`scalar_iff_integrated` identifies two conditions.

* The element $a$ after extension to complex coefficients acts by $b$ on the
  $K$-fixed space.
* The integrated operator of `rationalTest` on the entire space is $b$ times
  the integrated operator of the characteristic function of $K$.

`standardHeckeOperator_eq_level` identifies the standard operator on the
spherical vectors of an automorphic local realization with the action of
`rationalStandardHecke` after extension of coefficients.

## Origin and proof

These are consequences of `LevelCorner.toCorner_action` and the averaging
projection onto fixed vectors. Right invariance makes the corner operator
unchanged by precomposing with that projection. Its restriction to the image
therefore determines the operator on the entire representation. Both the
corner test and the averaging test include a factor of the inverse volume of
$K$, which cancels in the scalar comparison. For the standard double coset,
`sphericalHaar_real_self` gives volume one and `rationalStandardHecke_apply`
identifies the corner function pointwise. Applying the same action comparison
at the canonical p-adic topology gives the formula on local realizations.
