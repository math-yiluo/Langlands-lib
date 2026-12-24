# Haar volume in coordinates admitting linear contractions

`Wall.ContractingChart` consists of a homeomorphism $A\colon \mathbb R^d\to N$ and group automorphisms $g_i$ corresponding to linear isomorphisms $f_i$ with $f_i x\to 0$ for every $x$. This is a criterion for using ordinary coordinate volume in the unipotent integrals. It applies to a locally compact second countable topological group with Borel measurable structure.

Suppose a Haar measure $\mu$ has a continuous nonnegative chart density $\delta$ on an open neighborhood $U$ of zero, with $\delta(0)>0$. By Haar uniqueness, $g_i$ multiplies measures of images by a positive constant $c_i$. On $U\cap f_i^{-1}U$ the chart $A\circ f_i=g_i\circ A$ thus has the two continuous densities

$$\delta(f_i x)|\det f_i|\quad\text{and}\quad c_i\delta(x).$$

Equality at zero gives $|\det f_i|=c_i$. Cancelling the same factor now gives $\delta\circ f_i$ as a density for $A$ throughout $f_i^{-1}U$.

On overlaps these densities agree by uniqueness of continuous densities. Each point lies in all sufficiently late members of the cover, so the common value is the limit $\delta(0)$. `map_symm` assembles the restrictions on this countable cover to compute the full pullback of $\mu$. Consequently `isHaarMeasure_map` gives a Haar measure by pushing ordinary volume forward along $A$.
