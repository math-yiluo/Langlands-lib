# Joint estimates for a variable test in a trace coefficient

`JointTraceEvaluationStatement` gives the evaluation step in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, IX.8.7 (3), (10)–(11), printed pp. 1131 and 1134–1135
(PDF pp. 571 and 574–575). Each term of (9) before multiplication by
a central polynomial evaluates the spectral coefficient on a test varying
with the torus coordinate. For (10) the derivative is taken in that
coordinate. The estimate in (11) also uses spectral derivatives.

Let $B$ be a real normed space of tests, $Y$ the spectral variable space,
$E$ the parameter space and $G$ the real normed target, for instance
$\mathbb C$. Suppose $v(y):B\to G$ is linear and all evaluations
$v(\cdot)b$ are $C^{m+1}$ with derivative norms through order $m+1$ at
most $C\|b\|$ everywhere. On a fixed support region the constant can
absorb the inverse discriminant power of (3). Suppose $f:E\to B$ is
$C^m$ at $x$ and its derivatives there through order $m$ have norm at most
$A$. Both estimates include order zero.

For all $y$, the function $F(x',y')=v(y')f(x')$ is $C^m$ at $(x,y)$.
For $0\le j\le m$ one has
$$
 D_x^jF(x,y)[u]=v(y)(D^jf(x)[u]),\qquad
 \|D^jF(x,y)\|\le 2^j C A.
$$
The second derivative notation denotes the full derivative on the product
with its maximum norm. The lemma uses `TraceOperatorDerivativesStatement`.
The estimates for the translated tests and central polynomials are separate
from this evaluation step.
