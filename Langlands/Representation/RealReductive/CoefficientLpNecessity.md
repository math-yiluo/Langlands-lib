# Strict leading-exponent inequalities from integrability

`CoefficientExpansion.strict_leadingExponents_of_memLp` proves the necessity
direction of `IntegrabilityCriterion` for a chamber expansion with finite
leading exponents, under the continuity, centre-finiteness, compact-bifiniteness
and unitary split-central hypotheses. For every closed-chamber direction
\(H\) positive on at least one positive root, each leading exponent satisfies
\[
 \Re\nu(H)<(1-2/p)\rho(H).
\]

Suppose the largest leading real part \(m\) on this direction violates the
bound. The set `neutralRayFrequencies` consists of the shifted values
\(\nu(H)-m\) at leading exponents attaining \(m\). This set is finite and
purely imaginary. Every exponent comes from a leading exponent by subtracting
a sum of positive roots. Such a shift either vanishes on \(H\) or is bounded
below there by the least strictly positive root value. Together with the
finite gaps among leading real parts, this gives a uniform gap below the
neutral frequencies, including on walls.

For each offset \(T\) in the open chamber, restrict the expansion to
\(T+tH\) and multiply by \(\exp(\rho(T+tH)-mt)\). The result tends to zero
by `tendsto_exp_mul_norm_coefficient` and the assumed inequality on \(m\).
The ray polynomials have uniformly bounded degree. Applying
`hasSum_zero_of_neutral_exponentialFiber` at zero and restoring the factor
\(\exp(-\rho(T))\) shows that the subseries belonging to any maximal
frequency sums to zero for all open offsets and all compact factors.
`not_mem_exponents_of_hasSum_zero` then excludes every exponent of that
fiber, contradicting the choice of a leading exponent attaining \(m\).
