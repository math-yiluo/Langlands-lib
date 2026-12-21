# Scaling the diagonal block of a Hermitian rectangle

In `Langlands.Global.WeilSiegel`, `finiteBlockTuple` gives the finite level
coordinates of a diagonal vector with both hyperbolic coordinates set to zero.
It uses `finitePlaneLevelTuple` with the same basis of rational symmetric
levels as the hyperbolic map `finitePlaneLinear`.

`IsPlaneKernelLimit.scale_extendedRectangle` extends the argument of
`HermitianPlaneScaling` to a nonempty finite diagonal block. Assume a simple
rational division algebra with involution of the second kind and invertible
fixed diagonal entries. Fix a compact open additive subgroup $U$ of the
finite coefficient algebra, a compact $K\subseteq U$, a compactly supported
real-place Schwartz test and a reference block $x_0$. Write $B$ for
`finiteBlockTuple` and $L_y$ for the hyperbolic linear map at $y$. Suppose
$B(x)-B(x_0)\in L_y(U)$ for every $x\in T$ and $y\in K$. For every compact
open $S\subseteq T$, the kernel measure applied to the test on
$S\times K\times U$ equals a constant independent of $S$ times its first
factor's additive Haar mass $\delta(S)$.

Indeed, a preimage of the difference in $U$ gives equal full levels by
reconstruction from the trace coordinates. The diagonal phase at $x$ is
therefore the phase at $x_0$ multiplied by a hyperbolic character value.
Translation invariance on $U$ absorbs that multiplier after integration in
the last variable. This uses only pointwise existence of the preimage.
Fubini gives the factor $\delta(S)$ for each phase. Haar uniqueness gives
the same factor for the constant term. The identity
`IsPlaneKernelLimit.integral_extendedRectangle` then combines the terms.
