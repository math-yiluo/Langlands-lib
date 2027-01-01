# Compact pushforward using an affine chart

Let $Z$ be proper over $X$ by $\pi$, and let $i:Y\to Z$ and $m:V\to Z$
be two open immersions whose images cover $Z$. Write $U$ for their
intersection with maps $j:U\to Y$ and $n:U\to V$. Assume $\pi m$ is affine
and locally of finite type. All schemes are separated of finite type over
a finite field of characteristic different from $\ell$.

Suppose $B$ is a bounded constructible $\overline{\mathbf Q}_\ell$-complex
on $U$ of middle perverse degree at most zero. Assume that $Rj_*B$ pulls
back to zero along every map into $Y$ from such a scheme with image
disjoint from $j(U)$. Then `le_chartShriek` gives

$$
R(\pi i j)_! B\in{}^pD^{\le 0}(X).
$$

Set $A=n_!B$. The closed complement of $V$ in $Z$ factors through $Y$.
On $Y$, smooth base change identifies $i^*Rm_*A$ with $Rj_*n^*A$, and
$n^*n_!B\simeq B$. The assumed vanishing therefore kills $Rm_*A$ on
the closed complement (`zeroOnChartBoundary`).

`cleanChart` applies the unit of $m^*\dashv Rm_*$ to $m_!A$. On $V$ it
is invertible by the triangle identity and invertibility of the counit.
On the closed complement both terms vanish, using also
[vanishing of extension by zero](KummerBoundary.md). Open–closed detection
and $m^*m_!A\simeq A$ yield $m_!A\simeq Rm_*A$. Properness of $\pi$ and
composition of direct images now give

$$
R(\pi i j)_! B\simeq R\pi_* Rm_* A\simeq R(\pi m)_* A.
$$

The [smooth compact pushforward bound](SmoothShriek.md) in relative
dimension zero gives $A\in{}^pD^{\le 0}(V)$. The conclusion follows from
[the affine direct image bound](AffineUpperProof.md) for $\pi m$.
