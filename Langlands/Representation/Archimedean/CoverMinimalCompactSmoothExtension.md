# Smooth compact extension for a minimal parabolic

For a finite central cover and a minimal parabolic pair,
`isSmoothAlong_comp_coverCompactCoordinate` shows that pulling a smooth
function on the lifted maximal compact back along the compact Iwasawa
coordinate gives a smooth function on the cover. The compact coordinate is
locally a translate of an ordered product of compact one-parameter subgroups
with smooth parameters. Each coordinate projection is smooth, so the product
is smooth in the lifted compact charts. The equivalence of chart smoothness and
right derivatives turns compact right word smoothness into chart smoothness
before composition. The local pullback through the covering map then gives
ambient right word smoothness.

`extendMinimalCompactSmooth` multiplies this pullback by the normalized split
character at the chosen induction parameter. The transformation formulas for
the compact and split coordinates give the induced covariance using the
original compact Levi covariance. The extension is complex linear.

On the lifted maximal compact, the compact coordinate is the identity and the
split coordinate is zero. Hence the compact restriction recovers the original
function. At parameter zero this proves
`surjective_inducedFamilyToCompactSmooth_of_minimal`, identifying the range of
compact restriction with all smooth compact functions satisfying the Levi
covariance.
