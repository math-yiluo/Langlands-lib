# Passing to the full adelic orbital integral

`similitudeFullOrbitalMeasures` proves `SimilitudeFullOrbitalMeasures`. Write $D(a,y)=Z(a)y$ for `normOneDecompositionMulEquiv`. Since the twist fixes the first factor and restricts to the norm-one twist on the second, `fullFactorCentralizerProductEquiv` identifies the full twisted centralizer at $x$ with the product of the diagonal and the norm-one twisted centralizer at $x$.

Push the product of the diagonal measure and the given centralizer measure forward along this equivalence to obtain $M$. Both factors are two-sided Haar measures. Closedness and second countability give the regularity needed to apply `compatibleMeasureExists`, producing the full quotient measure $ν$.

Write the normalized positive measure as $c$ times the diagonal measure by Haar uniqueness. For the normalized measure, `isCompatible_fullFactor` gives compatibility of the transported norm-one quotient measure with ambient Haar and $cM$, using `map_normalizedPositiveHaarMeasure_prod`. Hence `IsCompatible.smul_eq_smul` identifies $ν$ with $c$ times that transported quotient measure. The same scalar occurs in the central average at every norm-one point. Pulling it through the integral and applying `twistedOrbitalIntegral_fullFactor` gives the equality.
