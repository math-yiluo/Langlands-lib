# The translated difference in the relative split integral

For \(R\subseteq Q\), `relativeGammaSplitIntegral` integrates the
\(\Gamma'_R{}^Q\) term in the relative split coordinates \(\mathfrak a_R^Q\).
It takes \(\Lambda^{T,R}\phi\) and the conjugate of the constant term
of \(\psi\) along \(R\), with the relative modular density.

For families of complex character parameters \(\lambda_j\), \(\lambda'_{j'}\) of
\(P_R\), `properRelativeGammaExponents` is the set of the exponents
`relativeGammaTermExponent` \(Q\), \(J'\), \(R\) of \((\lambda_j,\lambda'_{j'})\) over all
\(j,j'\) and all \(J'\) with \(R\subseteq J'\subsetneq Q\).
`HasRegularRelativePairLabels` is the edge test: for all \(j,j'\), every
\(\alpha\in Q\setminus R\) and the vector \(H\) with \(\beta(H)=0\) for \(\beta\in R\),
\(\beta(H)=\delta_{\alpha\beta}\) for \(\beta\in Q\setminus R\) and zero projection to
\(\mathfrak a_Q\), the exponent `relativeTruncatedInnerProductExponent` of
\((\lambda_j,\lambda'_{j'})\) does not vanish at \(H\). `properRelativeGamma_union_image`
records that \(R\cup S\) is a proper subset of \(Q\) for every proper subset \(S\) of
\(Q\setminus R\).

`relativeGammaSplitIntegral_sub_translate` assumes finite polynomial-orbit
decompositions for these constant terms, and the normalized chamber-edge
condition on each pair of labels. It expresses the difference between
the integrals at displacements \(X+B\) and \(X\) as a polynomial exponential
with exponents from the proper intermediate parabolics. The bound sums
the degree-plus-multiplicity bound of the two displacement terms over
the pairs of labels. `zero_notMem_properRelativeGammaExponents` proves
zero is excluded from that exponent set on the given domain.

The split-component orbit identities and the relative density combine
the unnormalized labels to \(\lambda+\overline{\lambda'}-2\rho_R\).
Each sum term is integrable in the split variable by the bounded support
of \(\Gamma'\). `allRootCone_normalizedEdge` identifies each negative
coordinate direction of the all-root parametrization with the negative
of a normalized relative edge. Thus each all-root cone denominator is
nonzero, and `relativeGammaIntegral_sub_translate` applies. The all-root
value cancels in the difference. The proper vertices have the stated
relative projection exponents by the split coordinate comparison.

This is the split-variable step for comparing the constant coefficients
of the periods before and after the compact-dependent shift in Zydor's
right-equivariance argument. [M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
