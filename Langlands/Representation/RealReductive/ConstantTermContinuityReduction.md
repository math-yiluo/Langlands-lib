# Reduction of the continuity of the constant term

`constantTermContinuityReduction` proves
`ConstantTermContinuityReductionStatement`. The two hypotheses give the
Schwartz seminorm bounds for the conjugation average and the spherical
decay estimate for the nilradical integral.

The estimate at the identity of the Levi and at \(Y=0\) gives integrability on
the nilradical of \(\Xi(n)(1+\sigma(n))^{-s}\) for some \(s\ge 0\). The proof
can increase \(s\) to make it nonnegative because \(\sigma\ge 0\). The local
integral calculus then proves smoothness of the normalized constant term in
joint exponential coordinates for every Schwartz integrand. Applying this
to the conjugation average gives the first conclusion.

For a fixed output exponent \(r\), the spherical decay estimate also bounds
the normalized integral of the weight by a constant times
\[
\Xi_L(m)(1+\sigma_L(m))^{-r}(1+\sigma(\exp Y))^{-r}.
\]
The two Levi invariant derivative words transfer to the corresponding ambient
words. The norm of the differentiated integral is bounded by the integral of
the spherical decay weight times the ambient seminorm. Taking the supremum
with the Levi weight cancels the factor
\(\Xi_L(m)(1+\sigma_L(m))^{-r}\). Multiplication by
\((1+\sigma(\exp Y))^r\) cancels the remaining split weight. This gives
`exists_constantTermSlice_seminorm_le` with one ambient seminorm on the right.

For a given list of split directions, the iterated derivative is the
constant term of the conjugation average acted on by the corresponding
sequence of operators \(R_{\iota(V)}+\rho(V)\). These operators preserve
Schwartz membership, so the one-seminorm estimate yields finiteness of the
Levi seminorms and proves the second conclusion. For the third, induction on
the split directions bounds the ambient seminorm by a constant times a
finite sum of seminorms of the initial function. At each step the triangle
inequality gives one seminorm with an appended right derivative and another
scaled by \(|\rho(V)|\). The two finite families are concatenated and bounded
using the larger of their two constants after scaling. The empty sequence
uses the conjugation-average bound. Composing with the one-seminorm
estimate gives the uniform bound in \(Y\).

The proof implements the differentiation and integration argument of Wallach,
*Real Reductive Groups I*, proof of 7.2.1, printed pp. 231–233. The spherical
decay input is the normalized nilradical estimate from Harish-Chandra,
*Harmonic analysis on real reductive groups I*, §10, Lemmas 1 and 2, printed
p. 130.

- `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
- `harish-chandra-1975-harmonic-analysis-real-reductive-i`, SHA-256
  `135a711b1e10b1db981fbfbb9fdc093f6a2ecf89797a93562ceb543bf9d03d5e`.
