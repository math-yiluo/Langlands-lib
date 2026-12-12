# Divergence in density-normalized coordinates

`densityWeightedDivergence` is \(\operatorname{div}(\rho V)\), expressed as \(d\rho(V)+\rho\,\operatorname{div}V\). For a smooth sum of fields with scalar coefficients, the product rule expands it into the coefficient derivatives and the weighted divergences of the component fields.

If a field preserves \(\rho\), the divergence-transposed derivative applied to \(\rho f\) is \(-\rho\,Vf\). The theorem `eval_localDensityNormalizedDistribution_vectorFieldDivergenceTest_eq_zero` therefore transports infinitesimal invariance to annihilation of the divergence-transposed derivative after density normalization.
