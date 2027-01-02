# Differentiation in operator norm

`TraceOperatorDerivativesStatement` is an analytic lemma for the passage
from (3) to (10)–(11) in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. II, IX.8.7, printed pp. 1131 and 1134–1135
(PDF pp. 571 and 574–575). In the trace application one fixes a spectral
plane $Y$ and a support region with positive lower discriminant bound.
The auxiliary tests in that region carry a norm controlling the test
orders in (3). A coefficient evaluated at $y$ acts linearly on the tests.
Differentiating this family in operator norm lets both the test and the
spectral variable vary. We allow a general real normed test space $B$ and
real normed target $G$, including $\mathbb C$ with its real scalar action.

Suppose $v(y):B\to G$ is linear and for each $b$ the function
$y\mapsto v(y)b$ is $C^{m+1}$. Assume for all $j\le m+1$ that
$$
 \|D^j(v(\cdot)b)(y)\|\le C_j\|b\|,\qquad C_j\ge0.
$$
Then $v$ takes values in bounded linear maps and is $C^m$ in operator norm.
For every $j\le m$, its derivative has norm at most $C_j$ and evaluation
on any $b$ gives the derivative of $v(\cdot)b$ in the same directions.
The extra order in the hypothesis is a sufficient condition. The order in
(3) can be chosen one higher before fixing the required test order. The
lemma does not construct the test space or establish the input estimates.
