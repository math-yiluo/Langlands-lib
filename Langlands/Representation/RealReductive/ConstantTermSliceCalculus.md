# Differentiation of the nilradical integral

Let \(N\) be the nilradical of a parabolic pair, \(\mu_N\) a Haar measure on \(N\),
and \(F\) a Harish-Chandra Schwartz function. Write \(W_s(g)=\Xi(g)(1+\sigma(g))^{-s}\)
and \(I_F(x)=\int_N F(nx)\,d\mu_N(n)\).

`RealReductiveGroup.norm_le_schwartzDerivativeSeminorm` applies the weighted
supremum estimate to a mixed invariant derivative of \(F\). A compact set of right
multipliers changes \(W_s\), for \(s\ge 0\), by at most a fixed upper factor.
`exists_sphericalDecayWeight_mul_le` combines the logarithmic comparison of
\(\Xi\) with the multiplicative Cartan length estimate. Inversion preserves both
\(\Xi\) and \(\sigma\), which gives the corresponding bound for left
multipliers in `exists_sphericalDecayWeight_mul_left_le`.

The hypothesis `ConstantTermXiEstimateStatement` at \(m=1\) and \(Y=0\) supplies a
decay exponent \(s\) for which \(W_s|_N\) is integrable. Increasing this exponent
to \(\max(s,0)\) decreases the weight. The compact translation bound then
dominates all right translates over each compact set by scalar multiples of
\(W_s|_N\).

`ParabolicPair.nilradicalIntegral_smooth_leftInvariantDerivative` realizes
\({}^0G\) as a closed Lie subgroup of \(\mathcal A^\times\). For each pair of
invariant derivative words it applies
`contMDiff_integral_of_dominated_invariantDerivatives` to the translated
integrands \(x\mapsto D F(nx)\). Each application of a left invariant derivative
prepends one direction to the left word. Compact neighborhoods provide local
integrable bounds, so the resulting integral is smooth on \({}^0G\) and its
left invariant derivative is the integral of the differentiated function.

`ParabolicPair.hasDerivAt_integral_zeroGroupExp_mul` treats the curve
\(t\mapsto\int_N F(\exp(tX)nx)\,d\mu_N(n)\). Its integrands have derivative
\((R_XF)(\exp(tX)nx)\), by the one-parameter subgroup identity. The compact
set of \(\exp(tX)\) for \(-1\le t\le 1\) gives the common bound for these
derivatives. The one-variable dominated differentiation theorem gives the
derivative \(I_{R_XF}(x)\) at zero.

The nilradical integrability input comes from Harish-Chandra, *Harmonic
analysis on real reductive groups I*, §10, Lemmas 1 and 2, printed p. 130.
The differentiation lemmas implement the use of this estimate in Wallach,
*Real Reductive Groups I*, proof of 7.2.1, printed pp. 231–233.

- `harish-chandra-1975-harmonic-analysis-real-reductive-i`, SHA-256
  `135a711b1e10b1db981fbfbb9fdc093f6a2ecf89797a93562ceb543bf9d03d5e`.
- `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
