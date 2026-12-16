# The continuous cutoff diagonal as a sum of Gram integrals

`CentreChart.haarFactor` is the positive scalar by which the central chart's
norm-one Haar measure differs from the fixed Haar measure. Restriction to a
fundamental domain and pushforward to the discrete quotient preserve this
scalar, as proved in `CentreChart.quotient_measure`.

`lineGram` evaluates `truncatedGram` at two equal parameters on the coroot
path. Suppose the two families agree on the imaginary axis with the right
convolutions of the same Eisenstein family by the two tests. Substituting
`corootPath_apply` and changing the quotient measure identifies each entry
with the quotient integral of the product of the two truncated convolutions,
scaled by the Haar factor. This is `lineGram_lineIntegral`.

For an `EisensteinLineExpansion` of scale \(\kappa\), adelic tests, a closed
matrix realization of positive size and a positive ray in relative rank one,
`lineGram_truncation` proves absolute integrability on the real line summed
over the basis for all sufficiently large radii. Moreover, writing \(z\) for
the central Haar factor and \(D(R)\) for the continuous diagonal on the
canonical height cutoff, it proves
\[
  \frac{\sum_j\int_{\mathbb R}\mathrm{lineGram}(R,j,t)\,dt}
       {z\,4\pi\,\kappa^2} - D(R) \longrightarrow 0.
\]
The proof combines `EisensteinLineExpansion.truncation` with the absolute
integrability and series identities of `LineIntegral`. The factor \(4\pi\)
accounts for both the spectral measure and the Weyl weight.
