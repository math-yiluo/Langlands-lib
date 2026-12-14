# Borel sections for continuous orbit maps

`exists_measurable_orbit_section` gives a measurable map $c:X\to H$ satisfying
$p(c(x))=x$ on the range of a continuous map $p:H\to X$. The domain $H$ is
nonempty, Hausdorff, second countable and σ-compact with its Borel structure.
The space $X$ is Hausdorff with measurable open sets. In particular this applies
to an orbit projection even if the group has a nondiscrete stabilizer.

The proof is a direct compactness construction. `HasCompactChoices` describes
nonempty compact sets $R(x)$ for which the test of meeting each fixed closed
set is measurable in $x$. To prove `HasCompactChoices.select`, enumerate a
countable basis and at step $n$ intersect the remaining choices with the
complement of the $n$th basic open set whenever the intersection is nonempty.
The closed-set tests stay measurable by a union and difference of the previous
tests. Nested compactness supplies a point in the intersection. Its membership
in each basic open set is determined by the corresponding failed avoidance
test, proving Borel measurability.

On a compact set $K$ take $R(x)=K\cap p^{-1}(\{x\})$ for $x\in p(K)$ and a
fixed singleton elsewhere. The tests are measurable because images of compact
sets are closed here. Finally, use `Measurable.find` to choose the first member
of a countable compact cover whose image contains $x$, allowing any index off
the range of $p$.
