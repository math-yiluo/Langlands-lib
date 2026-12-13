# Right convolution on smooth tests

For an operator $a$ satisfying `IsIntegralExchange` define the linear map
`rightTestAction` by
\[
(p*a)(x)=a(y\mapsto p(xy^{-1}))(1).
\]
This is the test function version of `rightConvolution` in the distribution
algebra. Support control for $a$ on the slice gives
$\operatorname{tsupp}(p*a)\subseteq\operatorname{tsupp}(p)K$.
Multiplying the slice by a test function of $x$ equal to one on this compact
set gives a product test. Applying $a$ in the second variable and evaluating
at one proves smoothness. Linearity follows from linearity on each slice.

Suppose $a$ commutes with left translations and the Borel measure $\mu$ is
right invariant. Then `integral_rightTestAction_mul` gives the bilinear
transpose formula
\[
\int_G(p*a)(x)f(x)\,d\mu(x)=\int_G p(x)(af)(x)\,d\mu(x).
\]
Indeed, exchange $a$ with integration on the two product tests
$p(xy^{-1})f(x)$ and $p(x)f(xy)$. Their integrals over $x$ agree by right
translation. Left equivariance identifies the action on the second slice at
one with $p(x)(af)(x)$.
