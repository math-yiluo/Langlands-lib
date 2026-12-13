# A linear change of variables on an open cone

Let $S$ be open and conull for additive Haar measure $\mu$. Assume the independent positive dilation hypothesis in `QuadraticDilationEstimateStatement`. The two consequences used here are
$$
sx\in S\quad(s>0),\qquad A_v x=x+vJx\in S\quad(|v|<1),\qquad x\in S.
$$
The coefficients of $x+Jx$ and $x-Jx$ are respectively $s/2,s/2$ in the first case and $(1+v)/2,(1-v)/2$ in the second. Continuity on $S$ gives almost everywhere strong measurability since $\mu|_S=\mu$.

Write $Xf(x)=Df(x)[Jx]$ and $c=(d/dv)_{v=0}\det(A_v)^{-1}$. The lemma `parts` proves
$$
\int Xf\,d\mu=c\int f\,d\mu
$$
for integrable $f$ smooth on $S$, vanishing outside a closed ball, with bounded first derivative on $S$. The determinant is differentiable by its finite expansion in a basis and positive near zero since it equals one there. The change of variables for additive Haar measure therefore gives $\int f(A_v x)\,d\mu(x)=\det(A_v)^{-1}\int f\,d\mu$ near zero.

On the other hand, for $x\in S$ the derivative of the integrand is $Df(A_v x)[Jx]$. Take $|v|<1$ and $|v|\|J\|<1/2$. Then $\|A_v x\|\ge\|x\|/2$. Outside the ball of twice the support radius this derivative vanishes, and inside it the bound is a constant times $\|Jx\|$. Dominated differentiation gives the identity by uniqueness of the derivative at zero. In particular no derivative is taken along a path crossing the exceptional set.

For smooth $w$ on the whole space and $s>0$, set $I(w,a,s)=\int w(x)a(sx)\,d\mu(x)$. The lemma `weighted_parts` applies the identity to this product when $a$ has bounded support and is smooth with bounded value and first derivative on $S$. Integrability follows from the value bound and compactness of the rescaled ball. The product and chain rules give the derivative bound on that ball, and linearity of $J$ gives
$$
I(w,Xa,s)+I(Xw,a,s)=cI(w,a,s).
$$
