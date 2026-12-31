# Products of distributions and comparison on slices

For a topological space $Y$, `IsStageFunctional` says that a rule from complex functions on $Y$ to $\mathbb C$ restricts on each `orbitalStage K` for compact $K$ to a continuous complex linear map. Thus the norm used at fixed support is the uniform norm. The stage consists of bounded continuous functions vanishing outside $K$. Values outside the union of these stages are unrestricted. On a Hausdorff space, compact sets are closed, so the union is exactly the space of continuous compactly supported functions.

Let $X_i$ be a finite family of nonempty locally compact Hausdorff spaces, with such a rule $d_i$ on each. A product functional `IsProductFunctional` is a rule with the same continuity and linearity on the product space, taking $x\mapsto\prod_i f_i(x_i)$ to $\prod_i d_i(f_i)$ for all continuous compactly supported factors. `SliceProductStatement` asserts existence of a product functional and uniqueness of its values on continuous compactly supported joint functions.

Suppose the families $d,e$ agree except possibly at $i$. Take continuous compactly supported joint functions $f,g$. If for every choice of the other coordinates
$$
d_i(y\mapsto f(x[i:=y]))=e_i(y\mapsto g(x[i:=y])),
$$
then any product functional for $d$ on $f$ has the same value as any product functional for $e$ on $g$.

This is an auxiliary analytic reduction for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1). The coordinate comparison is designed for the signed orbital sums at a finite level, where a test can depend jointly on several places. The local matching of slices is a hypothesis.
