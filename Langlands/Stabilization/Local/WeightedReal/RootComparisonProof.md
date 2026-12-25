# Smooth residual products for the real comparison

`rootComparison` proves `RootComparisonStatement`. Let \(T\) be the nonzero
restricted roots and \(I\) the given indivisible system in \(T\).

The geometric sum identity with arguments \(e^x,e^{-x}\) gives
\(B_H(n\alpha)=u_n(\langle\alpha,H\rangle)B_H(\alpha)\), since every term
of \(u_n\) is positive and \(n>0\). At zero every term is one. Uniqueness
of the indivisible representative and injectivity of scalar multiplication
on a nonzero vector identify both entries of the chosen pair in `residualBase`.
The residual function is smooth and positive even off the root set, where
the same finite formula or the constant one applies. The logarithm of this
function is smooth. Pairing with the dual parameter, exponentiating and taking
finite products proves `residualProduct_smooth`.

The inner product of a restricted root with a chamber point equals the
inner product of the original root with that point. Also, all positive
multiples have the same sign there. This gives `restrictedRoots_multiples`,
a union indexed by positive members of \(I\). It is disjoint by uniqueness.
For regular \(H\), the geometric sum identity splits the logarithm of each
base into the logarithm of the residual base and the common term
\(\log B_H(\alpha)\). In `cancel_multiple_factors` the exponent of the
common factor contains the evaluation of the dual parameter on the sum of
all coefficients on that ray. This vanishes by hypothesis. Multiplication
over the disjoint union proves `correction_eq_residual`.

The complement of the finite set of root hyperplanes is dense, so its filter
at zero is nontrivial. Continuity of the residual family implies convergence
of the original family along this filter. Finally, `tendsto_dPrime_fixed`
passes to the limit in the finite sum over faces. Each term uses either a
projected evaluation in a fixed chamber or zero, with all other factors
independent of the height.
