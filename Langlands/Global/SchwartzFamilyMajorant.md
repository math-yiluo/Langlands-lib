# A Schwartz majorant from uniform decay

Let $E$ be a finite dimensional real normed space. Suppose complex values
$f_i$ at points $p_i\in E$ satisfy $(1+\|p_i\|)^k|f_i|\le C_k$ uniformly in
$i$ for each natural number $k$. Then `exists_schwartz_majorant_of_decay`
produces a single complex Schwartz function $\phi$ with
$|f_i|\le |\phi(p_i)|$ for all $i$. Points may repeat and there are no
regularity hypotheses on the index set.

The proof adapts the dyadic bump construction in `SchwartzDyadicEnvelope`
to a family specified only by its polynomial estimates. Replace $C_k$ by
its nonnegative part and define `RapidEnvelope.weight` by

$$a_n=\inf_{k\ge 0} C_k 2^{-nk}.$$

At any point with $2^n\le 1+\|p_i\|$ every estimate in this infimum
bounds $|f_i|$. For each $k$ the bound of order $k+1$ makes
$\sum_n a_n (2^{n+1})^k$ converge by geometric comparison.

Choose a nonnegative smooth compactly supported bump at least one on the
open unit ball. Sum its dilates of radii $2^{n+1}$ with coefficients $a_n$.
Differentiation introduces only inverse powers of the radii, while a weight
of order $k$ costs a factor of at most $(2^{n+1})^k$ times the corresponding
Schwartz seminorm of the original bump. The summability above justifies
termwise differentiation and bounds all the seminorms of the sum.
At each point choose $2^n\le 1+\|p_i\|<2^{n+1}$. The term at this scale
alone dominates the prescribed magnitude. Finally include the resulting
real function in the complex numbers.
