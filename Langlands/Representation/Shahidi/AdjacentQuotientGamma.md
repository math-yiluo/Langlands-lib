# Reflection and the phased column integral

`reflectedQuotientMeasure_unipotentQuotientHaar` proves invariance of the canonical JPSS quotient measure under reflection. Reflection preserves regularity, nonvanishing and right invariance. The uniqueness theorem `exists_pos_smul_eq_of_rightInvariant_quotient` thus gives proportionality. Reflection preserves the principal level of depth one in both directions, so its quotient orbit has the same mass for both measures. The mass is positive and finite by compatibility with Haar measures, forcing proportionality factor one.

`adjacentPhasedQuotient` integrates the unfolded quotient function against the column character over an open additive subgroup. For a compact subgroup containing the averaging box, `adjacentPhasedQuotient_eq_gamma` gives its value
\[
 \zeta^{m+1}\,\Gamma(q^{-(1-s)})\,\kappa W(1).
\]
Here the two Whittaker functions belong to the models in the unequal-rank gamma equation after transport of the larger rank. The smaller function realizes `AdjacentForwardTest`, the larger restriction is constant on the embedded test level, and the functions share an averaging level. The formula requires integrability on the pivot quotient for every parameter and column, the measure conditions `AdjacentNormalization` and row self-duality, and regularity of the displayed gamma value.

The proof uses `adjacentWhittakerAverage_mem` for membership of the average in the larger model. `adjacentForwardTest_integral` evaluates the forward integral at every parameter. `adjacentExchange_eq_dual_average` and reflection invariance identify the phased quotient with the convergent dual integral for the same pair. Applying `adjacentGamma_dual_eval` gives the formula with the minus-identity scalar of the smaller model.
