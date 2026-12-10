# Quotient measures under open subgroup embeddings

Let \(f:G\hookrightarrow D\) be an open embedding of Hausdorff, locally compact,
second countable groups and let \(\Delta\subseteq D\) be closed. Suppose \(f(G)\)
meets every left \(\Delta\)-coset. The map `mapLeftQuotientMeasureOfOpenHom` sends
a measure on \(f^{-1}(\Delta)\backslash G\) to its pushforward under the quotient
homeomorphism induced by \(f\).

The theorem `IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq` identifies the
pushforward of a compatible quotient measure with a compatible measure on
\(\Delta\backslash D\), provided the ambient and subgroup measures on \(G\) and
\(f^{-1}(\Delta)\) are the respective pullbacks by restriction to the images.
The Haar hypotheses are right invariance and finiteness on compact sets for the
subgroup measures, with positivity on nonempty open sets for the source subgroup
measure. For counting measures on the two subgroups, the restriction condition
is `comap_count_subgroupComap`.

The proof uses the normalizing function and the nonnegative Weil integration
formulas of `Langlands.Analysis.Local.QuotientNormalizingFunction`. A normalizing
function on \(G\) extends by zero to \(D\). Each coset can be represented by
\(f(x)\), and a subgroup element \(d\in\Delta\) satisfies \(d f(x)\in f(G)\) exactly
when \(d\in f(f^{-1}(\Delta))\). Right invariance and the subgroup measure
restriction therefore make the extended function normalizing for \(\Delta\).
The nonnegative integral formulas now agree by the ambient measure restriction.
