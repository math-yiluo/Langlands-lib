# Spherical coefficient of the scalar Borel principal series

For an ordered Satake tuple, the normalized Borel induction on scalar-valued
functions and the normalized product induction of the associated rank-one
characters are equivalent. `scalarPrincipalSeriesEquiv` applies the equivalence
in `OrderedUnramifiedProductComparison` with the inducing tensor line identified
with the scalars. The order used in the explicit Borel character agrees with the
order of the p-adic datum on units.

Transport along the equivalence identifies the two spherical corner actions.
On the normalized product induction, `standardHecke_cornerAction_eq_sum` and
`principalSeries_sum_labelledRep` compute each standard operator. The scalar
Borel section is fixed by the spherical subgroup and has value one at the
identity. Its evaluation there supplies the normalized linear functional in
`PairedHecke.integral_translate_eq_mul_of_standard`. Right translation turns its
averaged coefficient into the left compact average of the scalar Borel section.
