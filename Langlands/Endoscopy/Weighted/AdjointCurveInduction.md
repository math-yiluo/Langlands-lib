# Integrating a positive tangent by successive corrections

Let $F_j$ be the principal height filtration of a split pinning over an
infinite field. Write $M$ for the maximal root height, with $M=0$ for
an empty root system. The target equation for $x\in F_1$ is
$A'=\operatorname{ad}(x)A$, with $A$ the adjoint action of a polynomial
curve starting at the identity.

`CanAdd p n w` means that for every pair $A,L$ as in
`AdjointCurve.Realized`, one
can increase $L_n$ by $\operatorname{ad}(w)$ with all lower coefficients
unchanged, obtaining another such pair. This property is additive in $w$
by doing the two corrections in sequence. For $n+1$ below the characteristic,
`canAdd` proves it on $F_{n+1}$ by successive inductions over the sums of
grades and root spaces. On each root space, apply `root_curve` to
$w/(n+1)$, then `Realized.append` with the resulting curve.

Starting with the identity curve, match the coefficients of $L$ to those
of the constant polynomial $\operatorname{ad}(x)$ in increasing order.
Both coefficients at index $n$ come from $F_{n+1}$, so the difference
can be corrected. After $M$ steps, all subsequent coefficients vanish by
$F_{M+1}=0$. This proves `realize_constant`, also in the case $M=0$.

Under $2M<\operatorname{char} k$, the degree bound for `Raises` puts $A$
in the range of `ev_solution` and `ev_add_solution`. Thus `curve` gives
the desired truncated exponential and its addition law in the adjoint
representation. The step from this law to additivity in the group is
separate.
