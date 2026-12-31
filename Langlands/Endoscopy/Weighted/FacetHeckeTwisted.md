# The incident alcove twisted by the first index

`Chart.exists_root_of_mem_leviWeyl` uses the chart's Levi coordinates to
identify reflection in a chart root with the corresponding permutation of
the split pinning's roots. Induction by right multiplication by generating
reflections and their inverses gives preservation of the set of chart roots.

For `Chart.Realizes.exists_twistedAlcove`, take an invariant direction $l$
which agrees with $c_0-v_0$ on the roots. Write $w$ for the linear part of
the inverse of the first index $n$. Its action on $l$ is invariant and has
the same root values as $n^{-1} c_0-n^{-1} v_0$ by the preceding result.
If one of these values vanishes, the corresponding root after transport is
a minimal Levi root by adaptedness. Acting on invariant test directions by
the inverse linear part shows that the original root is also minimal.

The resulting direction therefore satisfies the regularity condition of
`Chart.Realizes.exists_incident`. Taking a sufficiently small positive step
from $v$ gives a regular incident point with the required signs, in particular
on the roots occurring in depth zero at $v$.
