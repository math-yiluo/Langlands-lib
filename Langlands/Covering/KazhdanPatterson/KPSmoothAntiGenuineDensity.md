# Smooth testing of anti-genuine distributions

Let $\pi$ exhibit $E$ as a finite central covering of an adelic group with
smooth base of relative dimension $d$. Let $p:E\to H$ be a quotient map of
groups with kernel the image of an injection $\kappa:A\to E$ from a finite
abelian group. Fix a faithful coefficient character $\varepsilon$. The two
projections need not be identified in the argument.

`kpTraceAntiGenuine.mem_of_smooth` applies to a complex submodule of
$C_c(E,\mathbb C)$ closed under pointwise limits of sequences bounded in
modulus by a single compactly supported continuous function. If it contains
every anti-genuine `IsCoverTestFunction` for $\pi$, it contains every
continuous compactly supported anti-genuine function.

This is an application of `mem_of_multipliers`. `smoothMultipliers π p` is the
real algebra of continuous functions on $H$ whose pullbacks, viewed as complex
functions, belong to `smoothCoverAlgebra π`. To separate $p(x)$ and $p(y)$,
use `exists_smoothCoverAlgebra_avoid` to find a nonnegative smooth compact
test $b$ nonzero at $x$ and zero on the fibre of $p(y)$. The sum
$\sum_{a\in A} b(\kappa(a)z)$ descends to the quotient by reindexing and
quotient continuity. Its summands are smooth translates. The sum is positive
at $x$ and zero at $y$.

To obtain an anti-genuine test nonzero at $x$, use a new test avoiding all
other points of the fibre of $x$. In `KPGenuineOrbitFamily.average` only the
identity term contributes at $x$, and the character weights give the required
transformation under $A$. This finite sum of translates is smooth. Both this
sum and its products with pulled-back multipliers are compactly supported,
and `kpTrace_test_of_smooth` supplies their left levels. The products are
anti-genuine because the multipliers are constant on fibres.
