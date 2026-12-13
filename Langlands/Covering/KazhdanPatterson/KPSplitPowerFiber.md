# The power fibre over a regular diagonal matrix

The character relation `IsKPCharacterLift` in `KPCharacterLift` sums over all
matrices $t$ with $t^n=x^n$. This module derives a reindexing of that sum from
the split centralizer and star formulas in `KPSplitHeckeIntegralGeometry` and
`KPDiagonalStarSign`.

Take $x=\operatorname{diag}(d)$ with pairwise distinct $d_i^n$. Over any field,
`kpSplitPowerFiberEquiv` identifies the fibre with $\mu_n(F)^r$ via
$z\mapsto\operatorname{diag}(z_i d_i)$. Indeed, a root commutes with its power,
so `kp_glCentralizer_diagonalUnits` puts it in the singleton Levi. Taking the
determinants of the one-dimensional blocks gives its diagonal entries $b_i$.
Injectivity of the diagonal embedding gives $b_i^n=d_i^n$, so $b_i/d_i$ supplies
the inverse coordinates. Cancellation gives uniqueness.

`kpSplit_finsum_power_fiber` first turns the nested sum into one over the subtype
of roots and then transports it across the equivalence. For the nonarchimedean
local field and cocycle hypotheses of `kpTwistedStarMap_diagonalUnits`, the
corrected star lifts of every root and of $x$ equal the section at $x^n$.
Thus `kpSplit_finsum_star` removes the coefficient character factor for any
determinant twist and any complex weight. Taking the weight to be the Weyl
discriminant factor times the ordinary character gives the sum in the lift
identity before its normalizing constant.
