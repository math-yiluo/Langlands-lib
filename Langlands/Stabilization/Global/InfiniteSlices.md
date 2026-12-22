# Product tests at an infinite place

Arthur, *The endoscopic classification of representations*, §3.5, p. 163, (3.5.12), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 99, (4.3.31), use a test $f_v f^v$ at a distinguished valuation $v$. The choice of a valuation in Arthur §5.4, p. 285, (5.4.1)(c), and Mok §6.4, p. 178, (6.4.1)(c), motivates keeping the infinite places available. `InfiniteSlicesStatement` gives a closure property for this use of products.

Let $w$ be an infinite place. Write $[x,y]_w$ for the point with the $w$ coordinate of $x$ and all remaining coordinates of $y$. `CompactAt` says the infinite compact group $K$ is closed under this operation on its infinite coordinates. Assuming [the slice criterion](PlaceTests.md), the first assertion gives `CompactAt` when $K$ is maximal compact.

The second assertion assumes `CompactAt` and the [separation conditions](FiniteSlices.md) on the twist and the subgroup used for the central character. The spans of the local and complementary slices then satisfy `Splits`. More precisely, for locally symmetric Hecke tests $f,g$ with bounds $b,c$ the function
$$
t\longmapsto f([t,y]_w)\,g([x,t]_w)
$$
is again such a test. The new bound is uniform in the points $x,y$ and the tests with these bounds. It keeps the finite level of $c$ and allows a new infinite coefficient space. The product is pointwise, with a single inverse central character on the whole test and no measure factor. There is no assertion that general infinite tests are finite sums of these products.
