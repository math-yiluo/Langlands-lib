# Subtracting the complementary diagonal on compact cutoffs

Let $T$ act on complex $L^2(\mu)$ for a finite measure. Assume it has a jointly
continuous integral kernel $K$ with integrable rows. `PeriodCells.diagonal`
uses the limit of the matrix coefficients on normalized cell indicators
from `KPJointCellDiagonal`. It is defined by `limUnder`, with convergence
proved separately almost everywhere for the operators considered here.

`kernel_limit` identifies this limit for $T$ with $K(x,x)$. Acting on the
cell vector averages a row of the kernel, and pairing with the same vector
averages the result. For almost every $x$ all of its cells have positive
measure. By continuity, every sufficiently small square of a cell about
$x$ maps into a prescribed closed ball of positive radius about $K(x,x)$.
Convexity keeps both averages in that ball.

On a Borel space, let $T=S+Q$ with $S$ trace class. By `trace_diagonal` the
same matrix coefficients for $S$ have an integrable limit $d$ of total integral
$\operatorname{tr}(S)$. The theorem `split` gives convergence for $Q$ to
$K(x,x)-d(x)$ almost everywhere. For measurable compact cutoffs $D_i$ in a
Hausdorff space with $\mu(D_i^c)\to0$, `cutoff` concludes that
\[
 \int_{D_i} K(x,x)\,d\mu(x)-\int_{D_i}\operatorname{diagonal}(Q)(x)\,d\mu(x)
 \longrightarrow \operatorname{tr}(S).
\]
Continuity gives integrability on each compact cutoff. Absolute continuity of
the integral of $d$ handles the omitted sets. This applies even when $T$
lacks a global trace and the two cutoff integrals diverge individually.
