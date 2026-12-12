# Strict leading exponents and rapid decay

`CoefficientExpansion.HasStrictlyNegativeLeadingExponents` means that
\(\operatorname{Re}\nu(H)<0\) for every leading exponent and every closed
chamber vector on which at least one positive root is strictly positive.
This is the inequality in `IntegrabilityCriterion` at \(p=2\) in the
positive-chamber normalization of `CoefficientAsymptoticsStatement`,
where each term contains \(e^{(\nu-\rho)(H)}\).

`nu_lt_top_of_strict_leadingExponents` assumes this condition, finite
leading exponents, the closed chamber `GrowthCriterion`, and a positive
bound for the function on the maximal compact subgroup. For a minimal pair
of a group of inner type it gives finiteness of the order-zero Schwartz
seminorms on the zero group for every real weight exponent. The argument
combines the two criteria motivated by Casselman and Miličić,
*Asymptotic behavior of matrix coefficients of admissible representations*
(1982), Theorems 7.1 and 7.5, pp. 898–899 and 903–906.

## Uniform inequality

Suppose there is a positive root. A real part \(\phi\) satisfying the
strict inequalities is nonpositive on the central split space. Indeed,
if \(\phi(Z)>0\) there, adding a suitable real multiple of \(Z\) to the
regular vector makes the value zero without changing any root value.
For each simple root choose a vector \(T_i\) whose simple root coordinates
are the corresponding unit vector. Each \(T_i\) lies in the closed chamber
and gives a strict inequality. Taking a finite maximum over all leading
exponents and these vectors gives a common bound \(-\varepsilon<0\),
with any positive \(\varepsilon\) working for the empty family.
For a chamber point \(H\), the vector
\(H-\sum_i\alpha_i(H)T_i\) belongs to the central split space by
`ker_simpleRootEvaluation`. Applying the preceding bounds yields
\[
 \operatorname{Re}\nu(H)\leq-\varepsilon S(H),\qquad
 S=\sum_i\alpha_i.
\]

Apply the growth criterion with the linear functional
\(-\varepsilon S-\rho\). This bounds the function on compact translates
of the zero-group chamber by \(C(1+\sigma)^N e^{-\varepsilon S(H)-\rho(H)}\).
If there are no positive roots, `exists_simple_pos_of_mem_zeroChamber`
forces \(H=0\), and the bound on the compact subgroup gives this estimate
with \(N=0\).

## Weights

The comparisons in `MinimalChamberWeights` give \(\delta\sigma\leq S(H)\)
for some \(\delta>0\) and \(e^{-\rho(H)}\leq\Xi(\exp H)\).
Take \(n=\lceil r\rceil_+\) and use monotonicity in the weight exponent.
Both weights are invariant under the compact factors in the Cartan
decomposition. The expression in the supremum is thus bounded by
\(C(1+\sigma)^{N+n}e^{-\varepsilon\delta\sigma}\), which is bounded on
\(\sigma\geq0\) by the power estimate for the exponential in
`CartanXiSquareIntegrability`.
