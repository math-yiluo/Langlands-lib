# The inducing square density on the norm-one Levi

`normOneLeviSquareDensity` integrates the squared absolute value of an inducing
function over the compact right factor with its Haar probability measure.
`NormOneLeviSquareDensityStatement` asserts that for a square-integrable inducing
form this density is measurable and left invariant under norm-one rational Levi
points. Its integral over the norm-one rational quotient is finite.

Continuity of the inducing function gives a measurable nonnegative integrand on
the product before the compact integration. The rational transformation law
for the inducing function yields the density's invariance. Tonelli's theorem
identifies its quotient mass with the product square integral in
`isSquareIntegrableInducedForm_iff_normOneLeviSquare`, which is finite by the
square-integrability assumption.

This disintegration of the square norm in Delorme, *On the spectral theorem of
Langlands* (2023), §3.4, uses the norm-one restriction of the normalized slice
from Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*
(1995), I.2.17, pp. 37–38. On the norm-one Levi the inducing normalization
factor is one. The published Delorme PDF has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`
in the registered collection `delorme-2023-spectral-theorem-langlands`,
SHA-256 `e8b15973ea4ddbc7c7ba7f8fdf4eac5b42db2de9f74209baad19948cbfeb517b`.
