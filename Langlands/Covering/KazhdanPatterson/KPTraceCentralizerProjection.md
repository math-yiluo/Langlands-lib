# Projection of centralizer quotients

Let $p:G\to D$ be a proper group homomorphism with $D$ locally compact.
If $p(S)\subseteq T$, `kpTraceCosetProjection` sends $Sg$ to $Tp(g)$.
When $T$ is closed and $p(S)=T$, this map is proper. Indeed, lift a compact
set of target cosets to a compact set of representatives in $D$. Any point of
the inverse image has a representative mapping into this compact set, since
the correcting factor in $T$ lifts to $S$. Properness of $p$ then bounds the
inverse image by a compact set, and continuity gives closedness.

`kpTraceCosetProjection_measurePreserving` applies this observation to the
compatible quotient measures of `KPTraceQuotientMeasures`. Assume that the
ambient and subgroup measures push forward to their counterparts, the
subgroup measures are right invariant, and the target subgroup measure is
finite on compact sets and positive on nonempty open sets. The proper
projection preserves regularity of the quotient measure under pushforward.
For inner approximation use images of compact sets. For outer approximation
use the complement of the closed image of the complement of an approximating
open set. The identity `kpTrace_quotient_integral` for continuous compactly
supported functions now determines the pushforward measure.

For closed $S,T$ with $D$ Hausdorff and discrete subgroups $\Gamma,\Delta$ of
$G,D$, suppose $p$ is injective on $\Gamma$ and
$p(\Gamma\cap S)=\Delta\cap T$. The restriction $S\to T$ is proper.
Counting measures on the intersections correspond by `kpTrace_map_count`.
Thus, for corresponding measures on $S,T$ and compatible quotient measures,
`kpTrace_centralizer_covolume` gives equal total masses of
$(\Gamma\cap S)\backslash S$ and $(\Delta\cap T)\backslash T$ in the
extended nonnegative reals, including the case of infinite mass.
