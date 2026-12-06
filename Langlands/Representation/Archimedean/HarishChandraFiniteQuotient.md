# Descent of one-parameter actions

`representationOfSurjective` transports a monoid action through a surjective linear map \(q\) whose kernel is preserved. The value of the transported action on \(q(v)\) is \(q(\rho(k)v)\).

For a one-parameter subgroup \(\gamma\) with infinitesimal action \(B\), differentiation of each matrix coefficient at time \(t\) can be computed by differentiating \(\rho(\gamma(s-t))\rho(\gamma(t))v\) at \(s=t\). If \(q B=A q\) and its target is finite-dimensional, the descended coefficient curve satisfies the linear equation with operator \(A\). The proof of `map_representation_curve_eq_zero` passes to the coordinates of a finite basis and applies uniqueness to a curve with initial value zero. Thus every element of the one-parameter subgroup preserves the kernel of \(q\).
