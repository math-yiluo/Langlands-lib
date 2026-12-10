# The norm-multiplier map at finite completions

`finiteCompletion_normMultiplier_surjective` lifts every unit pair
\((z,c)\) satisfying \(z\bar z=c^d\), where \(d\) is the reduced
degree, to a similitude at a finite completion of the fixed field.
`finiteCompletionNormMultiplierLift` chooses a lift, and
`finiteCompletionNormMultiplierLift_spec` computes its norm-multiplier
image.

At a split place, `localReducedNormLift` gives a unit \(v\) with the
prescribed reduced norm in the first component. The two projections
`tensorQuotient` and `tensorQuotient` composed with the involution lift
\((v,v^{-1}c)\) to the scalar-extended algebra. They jointly detect
the similitude equation and the two inverse equations. The first
projection of the relative norm is the reduced norm of \(v\) by
`tensorProj_relativeNorm_eq_reducedNorm`. The norm-multiplier relation
then determines the second projection.

At a nonsplit place, the relative norm of the scalar \(c\) is \(c^d\),
so the target relation supplies the quadratic norm in Landherr's
local determinant criterion. This gives a similitude \(x\) of
multiplier \(c\). In the Hermitian matrix chart from
`exists_nonsplit_chart`, `exists_unitary_det_eq` realizes the
norm-one ratio \(z/\operatorname{Nrd}(x)\) as the determinant of an
isometry. Multiplying \(x\) by that isometry gives the required norm
and multiplier.
