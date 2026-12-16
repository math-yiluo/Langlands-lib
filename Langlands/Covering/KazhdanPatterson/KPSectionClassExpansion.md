# Compact trace expansions and elliptic powers

`kpTraceFiniteExpansion.class_sum` converts a finite regular elliptic expansion into a series on rational conjugacy classes. Given compatible geometric measures for the elliptic classes, apply `kpTraceClassSeries_hasSum` to the finite list. The hypothesis restricting the nonzero terms gives the support inclusion by `kpTraceClassSeries_support`. For every rational class equipped with geometric measures the series value is the weighted orbital term by `kpTraceClassSeries_term`.

Suppose $f,g$ are two class series with sums $L,U$. In `KPSectionPowerExpansion` the support of $f$ consists of classes whose $n$th power is regular elliptic, and the support of $g$ consists of classes represented by such powers. These are hypotheses on the geometric contributions. In particular, the cover series must exclude any scalar translates that are outside the power classes.

`KPSectionPowerExpansion.sums` reindexes $g$ by the power classes $Y$ and $f$ by pairs consisting of a power class $Y$ and a root class over $Y$. The latter change of variables uses injectivity of `kpTraceRootIndex` and summability over the dependent sum.

Assume $n>0$ and that the base field contains a primitive $n$th root of unity. By `kpTraceRoots.tsum_const`, a constant value $b$ on the roots over $Y$ contributes $nb$ in total.

* `compare` deduces $L=ndU$ when $f([x])=d g([x^n])$ for each rational $x$ with regular elliptic $n$th power. Each root class has a representative to which this equality applies, by `kpTraceRoots.exists_rep`.
* `isolate` assumes the trace relation, vanishing away from one power class $Y$ and constancy with value $b$ on its roots. The sums then give $nb=nd g(Y)$. Cancelling $n$ recovers $b=d g(Y)$.

This calculation applies the root count of `KPTraceGeometricSum` directly to compact trace expansions.
