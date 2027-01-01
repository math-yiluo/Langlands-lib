# Contraction of a finite combination of stable rows

`StableRowContractionStatement` gives the ordinary counterpart of the
multiplier calculation in `SignedRowContractionStatement`. Its inputs are
an affine group scheme locally of finite type over a characteristic-zero
nonarchimedean local field, an exponential chart $e$, and a coherent
family of measures as in `LieKernel.CoherentMeasures`. It uses the
geometric classes `ChartRows.groupClass` on rational points.

Suppose both $U$ and $t^2 U$ lie in the domain of the chart. Use the
normalized class systems for the trivial twist with factor one. Require
the centralizer measure at each representative to agree, after inclusion
in the group, with the measure of any regular Lie stabilizer equal to its
centralizer. This is the measure condition obtained after normalization
in `StableRescalingStatement`.

Consider two finite lists of rows, with the same complex coefficient on
each corresponding pair. On the initial side require regularity of the
parameters in $U$ whose exponential belongs to the indicated class. For
each pair, assume that both classes miss their respective chart regions
or there is a common $v\in U$ such that $e(v)$ belongs to the first
class and $e(t^2 v)$ to the second. No simultaneous choice of rational
representatives along the dilation is required.

Let the Lie space have dimension $d+r$. Take a chart test supported in
$e(U)$ and another chart test corresponding to its Lie test after
`regularDilation d t`. The second combination of raw stable sums on the
latter test equals the first combination on the original test times
$l^{-(d+2r)}$, with $l$ the Haar modulus of $t$. The exponent is the
dilation degree minus twice the dimension. The finite combinations allow
averaging whenever the rows for that average have the stated description.
The result does not construct the average or its matched twisted rows.
