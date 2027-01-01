# Contracting one principal transfer

`PrincipalContractionStatement` gives a sufficient condition for the bounded
matches in `RegularChart.Detects`. It combines `ChartLocalizationStatement`
with a common rescaling of orbital rows. The source and target distributions
$T_i,Z_i$ describe the matching equations. The target evaluations $Z_i$ are
on unprojected tests and can include a projection internally. Equalities of
all rows must imply matching after applying the given linear map $\pi$ to
the target test.

Only one source test $f_0$ needs a transfer at the initial scale. The target
rows are invariant, with supports separated by a clopen region $W$ whose
points are conjugate into an open part $V$ of the chart. Source evaluations
for rows outside $W$ vanish at $f_0$.

Let $u_n$ be source tests with twisted trace tending to a nonzero number.
At arbitrarily high levels $n$, for each row $i$ there must be a row $j$ and
a common multiplier $c$ such that
$$
 T_i(u_n)=cT_j(f_0),\qquad Z_i(b')=cZ_j(b).
$$
The second identity is required for all chart tests $b$ supported in $V$ and
their chart transports $b'$ after regular dilation by $t_n$. The index and
multiplier are chosen before those tests. A zero multiplier allows both
evaluations to vanish. For each fixed Lie test the specified target chart
must eventually implement this dilation. No separate limit of $t_n$ is needed
for the implication.

The initial transfer, support geometry, common rescaling and nonzero source
limit are inputs. With them, one fixed Lie test and coefficient one suffice
for detection on the projected chart.
