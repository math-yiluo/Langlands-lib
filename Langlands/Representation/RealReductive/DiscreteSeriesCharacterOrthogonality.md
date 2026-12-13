# Recognition by the global character integral

Let the norm-one group be the whole group. Suppose `π` and `σ` are
irreducible discrete series for the same Haar measure `μ` and `Θ` is a
regular character function of `σ` with trivial split character. For a
`K`-finite vector `x` of `π`, write `f(g) = ⟪x, π(g⁻¹)x⟫`. The theorem
`isEquivalent_of_discreteSeries_character_integral_ne_zero` proves

\[
  \int f(g)\Theta(g)\,d\mu(g)\ne0 \quad\Longrightarrow\quad \pi\simeq\sigma.
\]

The integral here is over the norm-one group. This is the direction of
Schur orthogonality used to recognize an unknown representation by a known
one. Passing from an elliptic Cartan integral to this global integral is a
separate issue.

## From the character to a coefficient

`exists_diagonal_of_discreteSeries_character_integral_ne_zero` adapts the
cutoff argument in `TemperedCharacterTraceOrderZeroReductionProof` to a
continuous square-integrable function with finite-dimensional span of its
left and right compact translates. Nonvanishing of the integral gives
integrability of the product with the character. Hölder's inequality and
the discrete-series hypothesis give integrability of each product with a
`K`-finite diagonal coefficient.

`OrderZero.common_trace` supplies finitely many `K`-finite vectors whose
diagonal coefficients compute the trace for smooth compactly supported
equivariant tests in the given translation space. The regular character
identity applies after extending the tests from the norm-one group. It
also gives local integrability by testing against bumps. Subtract the sum
of the diagonal coefficients from the character. The smoothed tests and
cutoffs in `OrderZero.continuous_pairing_zero` and `OrderZero.pairing_zero`
show that this difference pairs to zero with the original function.
Consequently some diagonal term has nonzero pairing. For the function `f`
above the translate bound follows from `K`-finiteness, and inversion
preserves the Haar measure.

## From a coefficient to the parameter

`isEquivalent_of_discreteSeries_coefficient_pairing_ne_zero` uses inversion
and unitarity to express the nonzero term as a value of `pairingForm` in
`DiscreteSeriesTemperedPairing`. The two discrete-series hypotheses and
Hölder's inequality give absolute convergence for every pair of
Harish-Chandra vectors. The nonzero form supplies an isometric intertwining
equivalence on the norm-one group, which here acts through every element
of the original group.

`HasDiscreteSeriesPairingDetection` asks for such a nonzero global pairing
for each irreducible discrete series, using a character with the formula
of a regular Harish-Chandra parameter on the specified compact Cartan.
For a connected group, `HasDiscreteSeriesPairingDetection.exhaustion`
uses the compact Cartan to identify the norm-one group with the whole
group. It then transports the detecting trace along the equivalence. This
proves `HasDiscreteSeriesParameterExhaustion` even if the detecting
representations have a different Hilbert universe.
