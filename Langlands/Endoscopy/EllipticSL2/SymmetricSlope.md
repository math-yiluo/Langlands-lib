# Smooth symmetric differences at a square root

This is an analytic lemma for the real elliptic orbital difference in
Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, equation (2.5.1) (PDF pp. 71–72). Its motivation is the
matrix with rows $(a+x,v+w)$ and $(v-w,a-x)$. For $a^2-db^2=1$ and
$d<0$, determinant one requires $w^2=x^2+v^2-db^2$. Subtracting the
two values at opposite signs of $w$ and dividing by $|w|$ gives the
analytic expression considered here. The lemma is derived independently
from smooth calculus.

Let $E$ be a finite-dimensional real normed space, $V$ a real Banach
space, $H:E\times\mathbb R\to V$ smooth and $q:E\to\mathbb R$ smooth
and nonnegative. Put $r=\sqrt{q(x)}$. Then `symmetricSlope q H` is smooth.
Its value for $r>0$ is
$$
 \frac{H(x,r)-H(x,-r)}{r},
$$
and at $r=0$ it is $2\partial_2 H(x,0)$. It vanishes whenever the whole
slice $H(x,\cdot)$ vanishes.

`radialSlope` defines $D H(x,t)=\int_0^1\partial_2H(x,ut)\,du$.
Smooth integration over a fixed interval and the fundamental theorem of
calculus give smoothness and $tD H(x,t)=H(x,t)-H(x,0)$. Write
$S H(x)=H(x,r)+H(x,-r)$ for `sheetSum`. Then
$S H=2H(\cdot,0)+q S(D(DH))$. At a zero of $q$ its derivative vanishes
by minimality, so the last term has zero derivative by continuity of
its second factor. This gives the same directional derivative formula
as the chain rule for positive $q$. For a fixed direction $v$ it is
$S$ applied to the smooth function
$$
 (x,t)\longmapsto dH(x,t)(v,0)
   +\tfrac12 dq(x)v\,D(\partial_2 H)(x,t).
$$
Induction on the order of differentiability now gives smoothness of
$S H$ for every smooth $H$. Applying it to $D H$ proves the result.
