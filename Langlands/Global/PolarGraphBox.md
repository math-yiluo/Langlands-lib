# The volume of a box along a polar graph

For a real linear endomorphism $T$ of a finite-dimensional real normed space $E$, `polarGraphBox T R` is the set of $x$ with both $\|x\|$ and $\|Tx\|$ at most $R$. Write $d=\dim E$. The estimates are derived for the graph on which a quadratic phase autocorrelation is evaluated.

Let $μ$ be additive Haar measure on $E×Y$, normalized so a fundamental domain for a countable subgroup $Γ$ has measure one. Impose a measurable additive subgroup $K$ in the second coordinate. Suppose the product of the graph box of radius $H>0$ with $K$ contains no nonzero element of $Γ$. Then `measure_polarGraphBox_le` bounds the product volume at any radius $R>0$ by $(2R/H)^d$.

Indeed, volume greater than one at radius $H/2$ would give two points differing by a nonzero lattice vector. Their difference would contradict the exclusion assumption. Scaling just the real coordinate gives the result, using uniqueness of Haar measure to reduce scaling to the product measure.

For an integrable nonnegative function vanishing off $E×K$, suppose

$$ f(x,y)\max(1,\|x\|,\|Tx\|)^{d+1} ≤ C. $$

Then `integral_le_of_polarGraphBox` bounds its integral by $2C(4/H)^d$. Cover the range of the maximum by dyadic intervals starting at one. On interval $[2^k,2^{k+1})$ the term is bounded by $C/2^{k(d+1)}$ times the indicator of the box at radius $2^{k+1}$ with the finite constraint. Summing the integrated majorants gives the geometric series of ratio $1/2$.
