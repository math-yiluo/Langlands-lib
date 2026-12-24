# Absolute normalization at the points of the weighted Lie integrals

This specializes the scalar comparison of `LeviWeightedComparison` to the
normalization in the passage from (5) to (6) in Waldspurger §5.4. It combines
the pinning comparison on generators with the comparison of full products
in `LeviFullReduction`. The argument applies to the covering Levi, including
its central torus.

Fix a pinned alignment `R`. For a twist `y`, `R.AbsoluteData y` specifies a
common match of roots, simultaneous generators for the splittings, and a
realization of the pinning with the same Weyl model bundle as an unramified
reference. The matching torus itself may be ramified. These data are inputs
to the comparison. In particular this calculation does not establish the
existence of such realizations.

Write $\lambda_t$ and $\lambda_s$ for the target and source lifts. The
comparison of the two base values uses `CommonGenerators.change` and the
pullback of the character. They cancel in `MatchedExpansion.scalar`.
`Reference.multiplier` then identifies the remaining multiplier. Rewriting
the two extensions at their normalized origins gives

$$
\kappa_y = \lambda_t(\delta)^{-1}\lambda_s(e_0\eta_0),
$$

where the target argument $\delta$ is `Q.L.q q.val` and the source argument is the
left translate `Q.L.P.left (R.matched y).e₀ (R.matched y).η₀`.
Thus `AbsoluteData.one_iff` characterizes normalization by `R.EqualLifts y`.
`equalLifts_of_mem` proves that equality when the arguments belong to the
respective unit cosets. Equal values after translation also suffice.

`AbsoluteData.compare` removes the scalar at the very point indexed by the
class and transporter in the face integral. `AbsoluteData.sum` specializes
`IntegralFamily.sum_matched` to that twist. Given `Q.Comparison` and these
data and equalities for every twist, `AbsoluteData.transferred` cancels the
average of the constant one using positivity of the number of twists. The
result is the sum of the pinned rational factors times the weighted values
`I.total` for the given integral family.
