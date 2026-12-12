# Derivatives of the normalized constant term

Write \(\phi_F(m,Y)=e^{-\rho(Y)}\int_N F(nm\exp Y)\,d\mu_N(n)\).
The module uses the hypothesis that \(\Xi(n)(1+\sigma(n))^{-s}\) is integrable
on \(N\) for some \(s\ge 0\). Under that hypothesis
`contDiff_constantTermSlice` proves smoothness of \(\phi_F\) in the joint
exponential coordinates of the Levi and split directions. The inclusions
`leviZeroLieInclusion` and `splitZeroLieInclusion` intertwine the intrinsic
exponentials. These maps give smooth plots for the ambient nilradical integral.

The invariant derivatives in \(m\) lift to the corresponding invariant
derivatives in the ambient group. For the left derivative, the Levi
exponential commutes with the split factor, so differentiation acts on the
ambient integral as in `nilradicalIntegral_smooth_leftInvariantDerivative`.
For the right derivative, conjugation by the Levi zero group preserves
\(\mu_N\). Change of variables moves the Levi exponential to the left of the
integrand, where `hasDerivAt_integral_zeroGroupExp_mul` applies.
`mixedInvariantDerivative_constantTermSlice` first transfers the right word,
whose derivatives preserve Schwartz membership, and then transfers the left word.

In the split direction \(V\), conjugation by \(\exp(tV)\) has modulus
\(e^{2t\rho(V)}\). After change of variables, the translated integrand
\(F(\exp(tV)nm\exp Y)\) appears with the factor \(e^{-\rho(Y)+t\rho(V)}\).
Differentiating gives the constant term of
\(R_{\iota(V)}F+\rho(V)F\), where \(R_{\iota(V)}\) is the ambient right invariant
derivative. This operator preserves the Schwartz space. Applying a right
derivative to the input appends its direction to each right derivative word
in the defining seminorms, and Schwartz membership is stable under addition
and scalar multiplication. `iteratedFDeriv_constantTermSlice_split` uses
the recursion for evaluated Fréchet derivatives to iterate this identity
in the order of the supplied directions.

These are the differentiation identities used in Wallach, *Real Reductive
Groups I*, proof of 7.2.1, printed pp. 231–233. The split change of variables
uses the modular character \(a^{2\rho}\) of the nilradical.

- `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
