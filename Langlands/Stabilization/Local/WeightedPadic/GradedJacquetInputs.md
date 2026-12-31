# Normalized Jacquet traces and the leading terms of twisted induction

`TraceImage.Graded.Reduction` gives sufficient conditions for
[`GradedJacquetStatement`](TraceImageDescent.md). These are internal
propositions for the rational charts. Their design comes from applying
Jacquet restriction to one generator of the filtration at a time. The
pointwise realization and decomposition are separate hypotheses here.

## Measures and normalization

Write $Q$ for a measured chart of $N$ in $M$, $i$ for its group embedding,
$z$ for the image of the twisted origin, $U$ for its radical and $r(m)$ for
`Q.L.chart.root m`. The map `induce Q` is the transpose of the normalized
constant term on tests, using the ambient character. The identity
`CentreInduction.NormalizedTrace` identifies this map on inducing traces
with the compact picture of [TwistedInduction](TwistedInduction.md).

For an action $\rho$ of the ambient group on $V$ with operator $A$, take
the quotient $q:V\to V_U$ by the span of all $\rho(u)v-v$. The predicate
`IsJacquetTrace Q ρ A t` requires an admissible action $\sigma$ and an
endomorphism $B$ of this particular quotient with
\[
 \sigma(m)q(v)=\frac{r(1)}{r(m)}q(\rho(i(m))v),\qquad
 Bq(v)=r(1)^{-1}q(\rho(z)Av).
\]
The distribution $t$ must be their twisted trace for the Haar measure of
$N$. The ratio reverses the square root in `inducingFactor`. Multiplying
these formulas gives the inverse factor $1/r(m)$ at the twisted point
$i(m)z$, as dictated by `Induces` at the identity of the section variable.

`Realization` asks for a single ambient test for each Levi test. It must
give the Jacquet trace value simultaneously for every admissible ambient
action with the specified intertwining law and every such quotient trace.
The quantifiers allow arbitrary endomorphisms satisfying this law. They do
not require the choice of test to be linear.

## The decomposition

For charts $C,D$ of the same ambient source, suppose the dimension of the
inducing group of $D$ is at most that of $C$. `Mackey` asks for a number
of leading terms depending only on these charts. For every inducing series
on $D$ and every imaginary parameter, the normalized Jacquet trace on $C$
must exist and decompose as follows.

* Each leading term belongs to the tempered trace span of the Levi of $C$
  and induces through $C$ to the original ambient distribution. The count
  is positive when $C=D$ and zero for strict dimension inequality.
* The remainder belongs to `lower C.N`, the span of inductions of arbitrary
  covariant distributions from strictly smaller admissible sources. The
  covariance is the one in [TwistedDensity](TwistedDensity.md).

The model for this condition is the double coset decomposition with full
Levi intersections contributing transported inducing data. Smaller
intersections can give non-tempered Jacquet constituents. This is why
`lower` allows arbitrary covariant distributions. On a test annihilating
proper tempered induction, the tempered kernel criterion and twisted
density on each smaller Levi are intended to annihilate that remainder.

## From charts to the filtration

The other hypotheses of `Reduction` are the normalized trace identity,
`Generation.FiniteCharts`, `Generation.IrreducibleSpan`,
`TemperedTraceStatement` in lattice universe zero, and
`TwistedDensityStatement`. The finite chart condition permits selecting
an irredundant family of induced spans at a fixed dimension. A positive
leading count for two distinct selected charts would force the inducing
span of the second into that of the first, by reinducing a leading term.
Thus the diagonal counts are the only multiplicities needed to normalize
the lifts. The conclusion uses the same representation universe throughout.
