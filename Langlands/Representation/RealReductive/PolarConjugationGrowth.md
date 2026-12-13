# Growth of conjugates on a polar ray

These are elementary estimates for the positive involution trace form
used in the Cartan decomposition (Wallach, *Real Reductive Groups I*,
1988, printed pp. 44–46). They extend the differentiation in
`CartanOrbitMinimum` to conjugation of an arbitrary ambient algebra element.

Write $C(t)=\exp(tX)a\exp(-tX)$ with $X$ self-adjoint and write $B$ for
`involutionTraceForm`. Then $C'=[X,C]$ and $q(t)=B(C(t),C(t))$ has
$q'=2B([X,C],C)$ and $q''=4B([X,C],[X,C])$, since $[X,-]$ is self-adjoint
for $B$. Thus $q'$ is monotone. For unitary $a$, moving $a$ across $B$
shows $q'(0)=0$. If $a$ does not commute with $X$, then $q''(0)>0$, so
$q'$ is nonzero at some point in $(0,1)$ and $q'(1)>0$.
`polarConjugateSpeed_le` uses the mean value theorem on $[1,t]$ to give
$q(t)\ge (t-1)q'(1)$ for $t>1$, using only positivity of $B$ and
self-adjointness of $X$ for this last inequality.
