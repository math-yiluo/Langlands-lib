# The weighted sum of the exponents

`IsDatumHeightEigenfunction D g s` asks that $g$ be nonzero and satisfy
$$g(x+P y)=\exp\left(-\sum_i s_i y_i\right)g(x)$$
for the projection $P$ of block heights along the central line. Expanding $P y$
in the projected coordinate vectors and inducting over finite sums shows that
the separate translation identities in `HasDatumHeightExponent` imply this
identity for the same witness in the translate span.

`IsDatumHeightEigenfunction.centred` chooses $x$ with $g(x)\ne 0$ and takes
$y_i=(D_i+1)t$. The projection vanishes, so cancellation gives
$\exp(-t\sum_i (D_i+1)s_i)=1$ for every real $t$. Differentiation at zero gives
$\sum_i (D_i+1)s_i=0$. `HasDatumHeightExponent.centred` applies this result to
the witness above. The proof uses the continuous real parameter, so the conclusion
is an equality in $\mathbb C$ without a period ambiguity.
