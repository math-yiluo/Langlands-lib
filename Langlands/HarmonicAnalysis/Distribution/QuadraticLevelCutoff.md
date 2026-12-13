# Concentrating tests near a quadratic cone

`scaledLevelTest` sends a real test $f$ to $f(x)g(nq(x))$ for smooth
$q$ and $g$. If $g$ has compact support and $q$ is nonzero almost everywhere,$
these tests pair to zero in the limit against every locally integrable complex
density $v$. Indeed the profile is bounded and eventually vanishes at almost
every point. The majorant is a constant times $|fv|$.

Let $q(x)=B(Px,x)$ for a self-adjoint projection relative to a nondegenerate
symmetric real form $B$. Suppose $D=(\Box_B-z)S$ vanishes off the cone $q=0$,$
where $S$ is the distribution of $v$. Under the same almost everywhere
hypothesis `quadraticLevel_mul_laplacian_defect_eq_zero` proves $D(qf)=0$.

Choose a smooth compactly supported bump $\psi$ equal to one near zero and put
$g(t)=t\psi(t)$. For $n>0$, $F_n=f g(nq)/n$ agrees with $qf$ near the cone.
Thus $D(qf)=D(F_n)$. By the projected quadratic product formula,$
$$
\Box_B F_n = (\Box_B f) g(nq)/n + (4df_x(Px)+2\operatorname{tr}(P)f)g'(nq)
 +4f(x)\cdot(nq)g''(nq),$
$$
where the last term denotes $4 f(x)\cdot (n q(x))\cdot g''(n q(x))$.
Applying the first limit to $g$, $g'$ and $t\mapsto tg''(t)$ proves that
$S(\Box_B F_n)$ and $S(F_n)$ both tend to zero.
