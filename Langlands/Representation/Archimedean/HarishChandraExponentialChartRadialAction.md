# Radial Casimir action in density-normalized chart coordinates

`fixedParameterDensityCasimirTest` takes the quadratic gradient in the fixed parameter, multiplies it by the chart density, and takes its divergence. For a test \(u\), this is

\[
\sum_i \partial_{(0,c_i)}\bigl(\rho\,\partial_{(0,d_i)}u\bigr),
\]

where \(c_i\) and \(d_i\) are the fixed-space basis and its invariant-form dual.

The coordinate Casimir is the weighted divergence of the ambient gradient. Splitting that gradient gives the fixed-parameter term and an infinitesimal conjugation term. A smooth compact cutoff equal to one near the test support realizes the latter as a divergence-transposed derivative on the same open domain. The density-normalized invariant distribution annihilates this correction.

The theorem `exists_eval_normalizedExponentialChart_fixedParameterDensityCasimir` consequently identifies the distribution's evaluation on the fixed-parameter expression with its evaluation on the group Casimir of the extended real test. It gives the identity on smaller open subdomains of the chart over a neighborhood of zero in the fixed parameter.
