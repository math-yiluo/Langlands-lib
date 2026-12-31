# Cyclic functionals and scalar extension

`cyclic_eq_on_normalized_trace` concerns a finite-dimensional central
division algebra $D/E$ of degree $d$, with $E/K$ finite of characteristic
zero. If $f$ is a $K$-linear map from $D$ to a $K$-space and
$f(xy)=f(yx)$, then

$$f(x)=f\big((\operatorname{Trd}_{D/E}(x)/d)\,1\big).$$

To check the identity, compose with an arbitrary $K$-linear functional on
the target. By `eq_trace_mul_reducedTrace` the result factors through the
reduced trace. The reduced trace takes the value $d$ on $1$, as one sees
from a splitting chart. Thus the two arguments have equal reduced trace,
and the dual of the target separates points.

`TraceTransfer.extend` extends a scalar-valued linear functional to an
extension $L/K$. Induction on tensors proves that cyclicity persists and
that a bilinear form obtained by applying a functional to a product retains
this description after scalar extension (`extend_pairing`).

For `extend_trace`, start with $l\circ\operatorname{tr}_E$ on
$\operatorname{End}_E(V)$, where $l:E\to K$ is $K$-linear and
$\dim_E V=d$. Extend it to $L$ and precompose with the map
$x\mapsto e(1\otimes x)$ for the given $L$-algebra isomorphism $e$.
This gives a cyclic map $D\to L$. By the normalized trace identity it
suffices to evaluate it on the center. The assumption that $e$ fixes the
embedded scalars and the trace of the identity on $V$ then give precisely
$l(\operatorname{Trd}_{D/E}(x))$ viewed in $L$.
