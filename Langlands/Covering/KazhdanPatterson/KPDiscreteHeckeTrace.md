# The KP discrete trace with a finite product of local tests

`kpHeckeProduct` multiplies the local operators of compact-open Hecke corner
elements in list order. This allows different groups, levels and measures at
different indices. No commutation between the local groups is needed.

Let $T$ be a trace-class operator on the KP automorphic Hilbert space with
range in the genuine discrete part, fixed by all the indicated local levels.
Let $B$ be an orthogonal irreducible decomposition of the discrete part. On each
genuine summand $X$ in $B$ with a nonzero common fixed vector, suppose that at
each index $w$ there is a smooth isotypic model on whose level-fixed vectors
the given corner element acts by the scalar $z(X,w)$. For any list $l$, with
$Y_l$ its product of local operators, `hasSum_kpDiscreteTraceWeight_mul_heckeProduct`
proves the absolutely convergent identity

$$
\operatorname{tr}(Y_l T)=\sum_X b_T(X)\prod_{w\in l} z(X,w),
$$

where $b_T$ is `kpDiscreteTraceWeight B T`, zero outside $B$. Each occurrence
of an index contributes a factor. This is the operator calculation for the
covering side of the spherical trace comparison. Identifying the scalars with
particular Satake evaluations requires local information.

The product commutes with orthogonal projection to any complete invariant
subspace by induction using `kpLocalHeckeOperator_projection`. In particular
it preserves the discrete part. Apply `hasSum_kpDiscreteTraceWeight` to $Y_l T$,
which is trace class by the ideal property. For the compression to $X$, move
the projection through $Y_l$. Every projected vector $P_X T x$ is still fixed
at all levels by equivariance. If it is nonzero, `kpGenuineL2.projection_zero`
forces $X$ to be genuine and the vector witnesses the common level condition.
The smooth scalar therefore transfers by
`IsKPL2RightTranslationIsotypic.heckeOperator_scalar`. The product acts on this
vector by the product of those scalars. The same formula holds on the zero vector.
Homogeneity of the trace of the compression gives the desired weight.
