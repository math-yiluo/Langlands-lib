# Truncating products on the norm-one quotient

For a pair of families indexed by a countable spectral label and a measured parameter, `normOneProduct` multiplies the first value by the conjugate of the second at the chosen norm-one representative. `truncatedProduct` first applies `normOneTruncation` to each factor at $RY$.

In relative rank one assume rational left invariance, a common cusp height $c$, a positive direction $Y$, and $c\le R_0\alpha(Y)$. For $R\ge R_0$, `truncatedProduct_eq` identifies the truncated product with the original product on `quotientCutoff` and with the product truncated at $R_0 Y$ on its complement. The proof uses `normOneTruncation_restrict` to apply `truncation_heightCutoff` to both factors.

`tendsto_truncatedSeries_sub` assumes absolute integrability across the labels and parameters on every height cutoff for the original product and globally for the truncation at $R_0 Y$. It proves eventual global absolute integrability for the moving truncation. The difference between the whole series of truncated integrals and the restricted series of original integrals tends to zero. This follows from `tendsto_cutoffSeries_sub` since the cutoffs are closed and eventually contain each point. The two integrability assumptions require separate estimates in applications.
