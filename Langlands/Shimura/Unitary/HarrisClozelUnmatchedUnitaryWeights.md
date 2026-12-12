# Vanishing weights for regular unitary norms without contributing conjugates

`unitaryReselectionSet U T` enlarges a preferred set `T` in a subset `U` of a group. It
adds all elements of `U` whose ambient conjugacy class misses `T`.
`unitaryReselectionSet_dichotomies` shows that if `a` belongs to the enlarged set or
has no conjugate in it, then this same dichotomy holds for each of `T` and `U`.
Indeed, a conjugacy class meeting `T` can use its representative there, and one
meeting only `U` can use any point of its intersection with `U`. In the trace
comparison, `U` is the group of rational unitary units and `T` consists of selected
coordinates of contributing unitary classes.

Let `D` be a Harris division datum and let `a` be the regular twisted norm of a unit
`δ` in its algebra. Suppose `a` is unitary and the fixed field
`regularNormFixedField D.toSecondKindInvolution δ` has a real place.
`exists_contributingPrincipalUnitaryConjugate` shows that a contributing adelic
unitary point in the ambient class of `a` gives a contributing principal point
whose rational coordinates are conjugate to `a`. The proof uses
`exists_rational_unitaryConjugate_of_regularNorm` to choose a rational unitary
representative and `exists_ne_zero_iff_isUnitaryContributing` to express its
contribution on the principal subgroup.

`unitaryContributingTotalWeight_eq_zero_of_no_contributingPrincipal` applies
this implication to each contributing Gram class. If there are no contributing
principal points in the ambient class, the set of contributing Gram classes is
empty and the sum of their weights is zero.

## Origin

Clozel (1991), §4.4, (4.15) and Lemma 4.6, pp. 125–126, compare the two trace
formulas by regular norm classes. The set construction and the weight vanishing
are internal consequences of representative reselection and rational
representability of the contributing adelic unitary classes.
