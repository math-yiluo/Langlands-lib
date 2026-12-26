# Splitting the initial exponential of the common orbit

`Refined.initialSplit` constructs the splitting used in `CommonShiftedExpansion` at any surviving twist. Its additional inputs are a geometric exponential on the covering group and membership of the negative of the extended covering vector in its domain. This is a consequence of the shifted orbit construction and functoriality of the exponential graph.

Write $x$ for the extended covering vector, $f$ for the composite map to the ambient group, $V=df(x)$ and $X$ for the shifted initial vector. `ShiftedClass.shift_sub_fixed` expands the shift and uses compatibility of the differential with base change and the adjoint action. Only the transported central direction remains in $X-V$, so every $f(g)$ fixes it.

Set $v=\exp(-x)$. The adjoint action of $v$ fixes $x$, and Galois equivariance makes $v^{-1}$ a rational point of the stabilizer in geometric coordinates. Functoriality gives $\exp(-V)=f(v)$ together with the ambient domain condition. The other condition $X\in\operatorname{dom}(\exp)$ follows from `Refined.initial_domain`. Applying `DiagramExp.residual_commutes` and `DiagramExp.factorization` yields

$$s=\exp(X)\exp(-V),\qquad sf(g)=f(g)s,\qquad \exp(X)=f(v^{-1})s.$$

This argument requires no separate exponential domain condition on the central shift.
