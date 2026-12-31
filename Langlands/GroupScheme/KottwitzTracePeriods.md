# Periods of transferred trace forms

`periods f` is the subspace of vectors $x$ such that translating the argument
of $f$ by any scalar multiple of $x$ leaves its value unchanged. For a
quadratic form in characteristic zero these are its radical directions.
The definition also applies to arbitrary functions in a `TraceDecomposition`.

`periods_trace_sq` works with a simple algebra and a linear functional $T$
that is nonzero at $1$ and satisfies $T(ab)=T(ba)$. The radical of
$T(ab)$ is a two-sided ideal, as in the argument for
`Langlands.Algebra.regularTraceForm_nondegenerate`. It is proper by the
value at $1$, so it is zero. For a surjective additive map $l$ to another
field, suppose $x$ is a period of $y\mapsto l(T(y^2))$ on $\ker T$.
Using translation by $x$ first at zero and then at $y$ gives
$l(2T(xy))=0$. Rescaling $y$ by arbitrary elements of the upper field
and using surjectivity forces $T(xy)=0$ for every $y\in\ker T$. Subtracting
$T(y)/T(1)$ times the identity extends this equality to the entire algebra,
so $x=0$. Only the upper field needs characteristic zero here.

`division_periods` applies this argument to the two trace-zero functions in
`TraceDecomposition.division`. Endomorphisms form a simple algebra by matrix
coordinates. For the division algebra the splitting chart identifies reduced
trace with matrix trace after extension, giving cyclicity and the value $d$
at $1$ for reduced degree $d$. Both upper-field dimensions are $d^2$ before
passing to the trace kernels. The traces are surjective so the two kernels
have equal dimension.
