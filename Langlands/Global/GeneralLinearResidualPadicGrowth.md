# Growth of the finite-place intertwining coefficients

`IsQuotientCombination` means that a vector-valued function of a complex variable is a finite linear combination of fixed vectors with coefficients satisfying `HasRightQuotientGrowth`. It needs no topology on the vector space.

For the balanced parameter $(z/2,-z/2)$, `hasStripExponentialGrowth_regularEval_balanced` bounds the evaluation of every regular function on the unramified character variety. This applies in particular to the denominator of a rational family. By the definition of the regular function algebra it suffices to treat the generators, which evaluate a character at a fixed tuple of units of the field. The formula `parameterCharacter_apply_eq` gives $\exp(zc)$ for a fixed scalar $c$. On a strip $a\leq\Re z\leq b$ the norm is bounded by
$$
 \exp(\max(|a|,|b|)|\Re c|)\exp(|\Im z|\,|\Im c|).
$$
The same bound with a changed coefficient applies to a nonzero constant raised to a linear exponent.

`balancedNormalizedValue_quotientCombination` proves the finite expansion for the **numerator** of a rational intertwining family evaluated on a flat Shahidi section at an arbitrary group element. It uses the compact restriction calculation of `ShahidiFlatNormalizedComparison` with the polynomial coefficients retained. The source compact restriction is independent of the parameter. The chart numerator therefore has a finite expansion with regular coefficients. After a parabolic times compact decomposition, evaluation on the compact factor and the parameter-zero inducing action give fixed vectors in the swapped tensor order. The remaining twist is a finite product of determinant powers with linear exponents. Thus the scalar coefficients even satisfy the exponential bound on all strips before passing to the quotient estimate. No holomorphy of the divided family is asserted.
