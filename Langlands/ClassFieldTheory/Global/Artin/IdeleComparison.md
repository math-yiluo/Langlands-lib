# Comparing principal idèles

`nyllIdeleEquiv` identifies NYLL's restricted product of local multiplicative
groups with `Langlands.Global.Ideles K`, the units of the adele ring.
`nyllIdeleEquiv_principalIdele` takes a principal idèle to the Library map
`diagonalUnits K` evaluated at the same element of `Kˣ`.

This is the comparison before passing to the quotient in
`IdeleClassComparison`. It uses `IdeleGroup.equivAdeleRingUnits` and its
principal idèle formula in NYLL's `MathlibComparison`. The right side is
the unit embedding defining `diagonalUnits`.
