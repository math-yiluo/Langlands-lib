# Norm density and local mass along Siegel rays

`traceLabel_genuine` puts the entire label space inside the closed genuine
subspace by taking the closed span. `trace_genuine_pointwise` turns the
$L^2$ identity for coefficient translations into a pointwise identity for
a continuous representative, using right invariance and full support of the
nonzero quotient measure.

`traceNormDensity` evaluates the squared absolute value of a function on
the KP quotient using a chosen lift from the linear adelic group.
For a continuous representative of a genuine vector with finite nonzero
right invariant quotient measure, `traceNormDensity_spec` proves that
this choice is immaterial. Indeed the lifts differ by a coefficient, and
the character of that coefficient has absolute value one. The covering
projection is a quotient map, so the density is continuous. Rational lifts
prove left rational invariance. On the norm-one rational quotient this
density pulls back to the squared absolute value of the representative.
The projection formula for the quotient measures therefore gives finite
integral there.

`traceNormDensity_rayTail` applies `normOneSiegelRayTail` to this descended
density. For a torus point $a$ whose natural powers lie in the weak chamber
of threshold one, with at least one positive simple-root logarithm, and a
compact subset $W$ of the linear norm-one group, it gives
$$
 \frac{1}{\delta(a^l)}\int_W D_f(a^l s)\,ds\longrightarrow 0
 \qquad(l\to\infty).
$$
Here $a^l$ acts by the norm-one map of the Siegel setup, $D_f$ denotes
the density, and $ds$ is Haar measure on the norm-one group. The conclusion
concerns integrated mass along a fixed ray.
