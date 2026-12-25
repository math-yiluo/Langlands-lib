# Propagation by one dilation

`Langlands.Endoscopy.Tempered.raySection` proves
[`RaySectionStatement`](RaySectionStatement.md).
Put $y_n=\eta(b_n)$ and $u=s^2$. Continuity gives $y_n\to x$, and
$u(t\cdot y_n)\to u(t\cdot x)=x$. Choose $N$ so that for every $n\ge N$
the section has invariant $b_n$, the row covers this fiber, and the local
conjugacy assertion applies to $u(t\cdot y_n)$.

At $N$ choose $j$ and a conjugator by coverage. Inductively suppose
$y_n=u^n(d^{-1}\cdot X_j)$. By invariance and preservation of fibers by
$u$, the point $u(t\cdot y_n)$ has the same invariant as $u^{n+1}X_j$,
namely $b_{n+1}$. Thus $k\cdot y_{n+1}=u(t\cdot y_n)$ for some $k$.
Moving the group elements past scalars gives
$y_{n+1}=u^{n+1}((k^{-1}td^{-1})\cdot X_j)$. This keeps $j$ fixed.
