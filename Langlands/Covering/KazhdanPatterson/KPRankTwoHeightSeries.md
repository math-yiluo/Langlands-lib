# Canonical cutoff expansion and norm-one truncated series

`canonicalProduct` pairs two families at the canonical quotient representative, dividing by the squared real scale $\kappa^2$ as in `scaledPair`. When both families are invariant under the canonical rational subgroup, `canonicalProduct_pullback` evaluates this product using the norm-one representative. Indeed, the homeomorphism on the quotient is induced by inclusion, and the chosen representative of the resulting class differs by a left translation in that subgroup.

Suppose a function $L$ of compact cutoffs has the absolutely integrable series expansion for `canonicalProduct`. Assume also that at arbitrarily large radii, the products of the two separately truncated factors divided by $\kappa^2$ are absolutely integrable across the labels, quotient and parameter. In relative rank one, `tendsto_truncatedSeries_sub_canonical` gives

$$
\frac{1}{\kappa^2}\sum_j\int_X\int_{G(F)\backslash G(\mathbb A)^1}
 (\Lambda^{RY} f_{j,x})(q)\overline{(\Lambda^{RY} g_{j,x})(q)}\,dq\,d\sigma(x)
 - L(C_R) \longrightarrow 0,
$$

where $C_R$ is `canonicalHeightCutoff` and the norm-one measure is `normOneRationalQuotientHaarMeasure`. The proof transports the expansion via `canonicalHeightCutoff_series`, chooses a single integrable truncation beyond the common height bound and applies `truncatedProduct_eq` and `tendsto_cutoffSeries_sub`. Division by the scale commutes with both integrals and the sum.

`lineConvolution` arranges the arguments of `convolvedEisenstein` in this order. The specialization `tendsto_truncatedSeries_sub_diagonal` takes the compact expansion of the continuous diagonal with `eisensteinPair` and the half spectral measure. Left invariance on the relative line passes to the convolutions. Absolute integrability of the truncated products at arbitrarily large radii remains a hypothesis.
