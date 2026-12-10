# Compact chart jets of continued intertwiners

`kpReducedWordChartAmplitude` is the cutoff amplitude for a lifted
archimedean chart in the reduced-word expansion. It uses the flat input
section at each finite anchor and the output Iwasawa height with the negative
Weyl-transformed parameter.

`exists_continuousOn_kpContinuationCutoffJet` applies the compact jet
continuation theorem to this amplitude. It assumes the weighted reduced-word
formula in the convergence chamber, scalar meromorphy on the specified
regular domain, and archimedean smoothness of the continued sections there.
On an open lifted chart with purely archimedean projection, a smooth cutoff
supported in a compact set gives continuous compact jets of every finite
order on that domain.

The construction combines the reduced-word chamber expansion with
`continuousOn_of_kpWeightedChartJetProfiles`. Fixed finite projections give
smooth logarithmic Iwasawa norms in the lifted chart variables. Exponentiating
the spectral pairing gives the two height factors, which are entire in the
parameter at each fixed pair of chart points. In the chamber the normalized
intertwining identity cancels the output height. The remaining factors,
including the cutoff, give the weighted integrals whose jets continue by the
finite-profile theorem.
