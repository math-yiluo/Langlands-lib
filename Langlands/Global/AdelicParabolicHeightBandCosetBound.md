# Polynomial bounds for parabolic cosets in a height band

Let \(P\hookrightarrow G\) be a closed inclusion of affine group schemes over
a number field and let \(K\) be an Iwasawa compact subgroup. Fix a closed matrix
embedding \(\rho\) of positive dimension to measure the adelic matrix height
\(H_\rho\). Suppose another representation realizes the image of \(P\) as the
exact stabilizer of a coordinate line.

`IsIwasawaCompact.parabolicHeightBandCosetBound` proves
`ParabolicHeightBandCosetBoundStatement`. There is a rational character \(\chi\)
of \(P\) such that for each lower bound \(L\) there are \(d\geq 0\) and a
nonnegative summable weight \(b\) on the rational left cosets \(c\) with
\[
  \mathbf 1_{\{L\leq h_K(cg)(\chi)\}}\leq b(c)H_\rho(g)^d.
\]
Here \(cg\) uses the chosen rational representative of \(c\).
`ParabolicHeightBandCosetBoundStatement.exists_tsum_indicator_le` sums the
inequality in the extended nonnegative reals. In particular the count is
bounded by \((\sum_c b(c))H_\rho(g)^d\).

The character comes from
`exists_height_le_sub_log_parabolicProjectiveEmbedding`. At rational
representatives it bounds \(h_K(c)(\chi)\) by a constant minus the logarithmic
height of the associated projective point \(e(c)\). The embedding \(e\) is
injective, so `summable_projectivization_mulHeight_rpow` gives summability of
the restricted inverse powers \(H(e(c))^{-s}\) for a positive \(s\). The real
character parameter \(s\chi\) gives the height power
\(\exp(s h_K(cg)(\chi))\). The inequality
`IsIwasawaCompact.iwasawaHeightPowerPolynomialBound` bounds this exponential by
a constant times \(H(e(c))^{-s}H_\rho(g)^d\). On the lower height band the
exponential is at least \(\exp(sL)\), which gives the claimed majorant after
rescaling.
