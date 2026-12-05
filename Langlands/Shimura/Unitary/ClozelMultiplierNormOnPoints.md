# The norm of the similitude multiplier in real and finite coordinates

`CentralSimpleUnitaryData.clozelMultiplierNormOnPoints e` transports the
character `|ν|^(e/2)` of `clozelMultiplierNormTwist` to the product of
the real and finite adelic similitude groups.

`rationalMultiplier_characterUnits` identifies evaluation of the
scheme multiplier on affine points with the multiplier of the
corresponding similitude over the coefficient algebra. Character
naturality then identifies the two projections of the multiplier
idele with the multipliers of the infinite and finite projections.

By `clozelMultiplierNormOnPoints_real`, the value at `(g, 1)` is the
`e`-th power of the positive square root of the absolute real
multiplier of `g`. The proof uses the single real place of `ℚ` and
the idelic absolute value in `IdeleAbsoluteValue`.
`clozelMultiplierNormOnPoints_exists_open_finite` gives an open
subgroup on which the finite component is trivial. It is the
preimage of the open subgroup of finite ideles integral with
integral inverse at every place, which has idelic absolute value one.
