# Varying one place in a summable trace comparison

`KPTraceSliceStatement` formalizes the algebraic step from a product comparison to a one-place comparison, as in Flicker and Kazhdan, *Metaplectic correspondence*, §20, equations (20.1)–(20.2). It keeps the nonzero comparison constant $C$ of `KPTraceComparisonStatement` and allows an infinite summable family. Each local test space can encode a pair of matching functions together with the restrictions at its place.

Suppose $\prod_v t_v(x_v)=C\sum_i\prod_v T_{iv}(x_v)$ for all tuples of tests, with the series summable. Fix tests away from $w$ with nonzero left traces. Write $c=\prod_{v\ne w}t_v(x_v)$ and $m_i=\prod_{v\ne w}T_{iv}(x_v)$. Then $c$ and $C/c$ are nonzero and for each test $y$ at $w$ we have a summable identity

$$t_w(y)=\frac Cc\sum_i m_i T_{iw}(y).$$

If the left side is nonzero, some index contributes a nonzero term. If the weighted terms for this test are nonnegative integers, their support is finite and the same identity holds as a finite sum. The support may depend on the test.

`kpTraceSlice` updates the tuple at $w$, factors the products and divides by $c$. The nonvanishing assertion follows by contradiction. For finiteness, `finite_trace_support` uses convergence to zero along the cofinite filter to exclude all but finitely many terms with norm above any positive threshold. `finite_integral_trace_support` takes the threshold to be one.
