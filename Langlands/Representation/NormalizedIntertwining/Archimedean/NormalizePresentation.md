# Scalar normalization of archimedean meromorphic presentations

`normalizePresentation` constructs the presentation of \(r^{-1}M\) from a
presentation of \(M\), a choice of parameters for the normalizing factor
\(r\), and entire pair epsilon factors. It multiplies the old denominator by
the numerator of \(r\), and multiplies both the operator numerator and its
compact-chart realization by the denominator of \(r\). It requires a point
where the new denominator is nonzero. The two scalar factors are entire by
finite products and the affine dependence on the parameter differences.
`normalizePresentation_isNormalized` verifies the defining cleared equality
when the input is an unnormalized presentation and the chosen parameters
present the blocks. `normalizePresentation_value` is the corresponding
identity of values.

For chosen real or complex parameter lists with all real exponents zero, the
dual exponents are also zero. The right half-plane regularity of the pair
\(L\)-factors therefore gives nonvanishing of their entire reciprocals at
\(1+s_i-s_j\) on the closed inversion cone and at \(s_i-s_j\) on the strict
inversion cone. Each epsilon factor is an entire unit, so the two products
give the nonvanishing bounds in `realNormalizingFactors_ne_zero_of_tempered`
and `complexNormalizingFactors_ne_zero_of_tempered`.
`normalizedHolomorphicAt_of_unnormalized` gives holomorphy where an
unnormalized presentation is regular and the numerator factor is nonzero.

The scalar quotient is the one in C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1,
printed pp. 607–608. Source ID `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
