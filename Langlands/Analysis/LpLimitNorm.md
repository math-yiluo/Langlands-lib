# Limiting inner product norms from normalized Lᵖ norms

Let $T$ map a complex vector space linearly to complex functions on a measure space, with $Tx$ in $L^p$ for all $p>2$. Fix a nonzero vector $v$ with positive $L^p$ norms throughout this range. Suppose that for each nonzero $x$ and each $y$ there is a constant $C$ independent of $p$ with
$$\|Ty\|_p\le C\|Tx\|_p.$$
Then `nonempty_lpLimitNorm` supplies a norm on the vector space satisfying the parallelogram law. Its value at $x$ is the limit of $\|Tx\|_p/\|Tv\|_p$ along `lpEndpoint`, an ultrafilter approaching $2$ from above. This formulation allows applications to matrix coefficients even when their square integrals diverge.

The construction is derived from compactness and the upper Clarkson inequality. With $x=v$ the domination assumption puts each ratio in a compact interval. Taking all limits along the same ultrafilter preserves homogeneity and the triangle inequality. Taking $y=v$ gives $1\le C N(x)$ for every nonzero $x$, so the limiting norm $N$ separates points.

For `lpNorm_add_sub_rpow_le`, apply superadditivity of the power $p/2$ on the nonnegative reals to the two squares $|a+b|^2, |a-b|^2$. The scalar parallelogram law and the convex midpoint bound for that power give an upper bound $2^{p-1}(|a|^p+|b|^p)$. Integrate and divide by $\|Tv\|_p^p$. Continuity of real powers as $p$ tends to $2$ gives
$$N(x+y)^2+N(x-y)^2\le 2(N(x)^2+N(y)^2).$$
Applying this inequality to $x+y,x-y$ gives the reverse inequality by homogeneity. The fields of `LpLimitNorm` thus supply the data for Mathlib's `NormedAddCommGroup.ofCore`, `NormedSpace.ofCore` and `InnerProductSpace.ofNorm`.
