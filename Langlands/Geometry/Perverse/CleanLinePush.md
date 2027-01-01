# Compact pushforward after a nontrivial Kummer twist

Let $X$ be smooth and separated of finite type over a finite field $k$
of characteristic different from $\ell$. Let $p:Y\to X$ and $q:Y\to
\mathbf A^1$ exhibit $Y$ as the product, and let $j:U\to Y$ and
$b:U\to\mathbf G_m$ exhibit $U$ as the pullback of the punctured line
along $q$. Take $A$ in the bounded constructible category on $Y$ which is
dualizable on an open containing the zero section. Let $L$ be the
Kummer line defined by a primitive $n$th root of unity in $k$ for $n>0$
and a nontrivial character of $\mathbf Z/n$ with values in
$\overline{\mathbf Q}_\ell$.

For $B=j^*A\otimes b^*L$, `le_kummerShriek` proves the implication

$$
B\in{}^pD^{\le 0}(U)\quad\Longrightarrow\quad
R(pj)_!B\in{}^pD^{\le 0}(X).
$$

`lineCharts` constructs $Z=X\times\mathbf P^1$ and the chart $V$ at
infinity by pullback. The ordinary affine chart has pullback $Y$ by
cancellation of cartesian squares. The two charts cover $Z$ by
`chartsCover`, which pulls back the covering of the projective line.
`lineOverlap` pastes the square defining $U$ with the standard chart
intersection square, whose transition function is inversion, and cancels
the square defining $V$. This identifies $U$ as the intersection of $Y$
and $V$ over $Z$. The projection $Z\to X$ is proper and $V\to X$ is
affine of finite type by base change.

Smoothness of $X$ gives smoothness of $q$. Hence
[the Kummer boundary calculation](KummerBoundary.md) gives the required
vanishing of $Rj_* B$ on the complement of $U$ in $Y$. Applying
[the two-chart pushforward bound](AffineChartPush.md) finishes the proof.
