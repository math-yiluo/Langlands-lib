# Shifted tensor identities for scalar central actions

`tensorCentralPolynomialAction` evaluates a polynomial over the enveloping center on a tensor product. Each coefficient acts on the first factor and each power of the variable acts through the diagonal enveloping action. When the center acts on the first factor by a scalar character, this evaluation is ordinary polynomial evaluation after specializing the coefficients by that character.

For a finite weight basis whose indexed weights are permuted by every Weyl element, `exists_centerPolynomial_map_highestWeightCharacter` supplies a polynomial over the center whose specializations give the shifted products. Its tensor evaluation vanishes on each Verma module by `aeval_prod_sub_highestWeightCharacter_eq_zero`. The Verma family has zero common annihilator, so `tensorLift_sum_mul_eq_zero_of_faithful_family` transfers this identity to any first factor. Specialization by its scalar central character proves `aeval_prod_sub_highestWeightCharacter_eq_zero_of_centralAction`.

The spectrum theorem uses a central element whose value is zero under each shifted character and nonzero under a hypothetical additional character. The identity makes its diagonal action nilpotent. Its generalized eigenspace for the nonzero value is therefore zero.
