# Correcting the lift of a relative torus class

`descentGauge` proves `DescentGaugeStatement` under `Presentation.Laws`. The calculation corresponds to Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9 (9)–(10), pp. 864–865, and the torus differentials on p. 866. It takes the relative presentation and the lifted cochains as data.

## Reading the class equation

Write $p$ for `proj` and $o$ for `out`. The two cycles $x,y$ have middle and last entries $(pV,o(t))$ and $(p\beta,1)$. Their classes agree exactly when $x/y$ is a boundary. Since `D.A` is trivial, the left entry is automatic and the two remaining entries of a boundary are $\sigma(b)/b$ and $D.g(b)$ for $b\in D.B$.

In `lift_equation`, surjectivity of $p$ gives $b=p(a)$. Put $V_a(\sigma)=V(\sigma)\sigma(a)^{-1}a$. By equivariance, `lift_middle` rewrites the middle equation as
$$
\frac{\sigma(p(a))}{p(a)}=\frac{p(V(\sigma))}{p(\beta(\sigma))}
\quad\Longleftrightarrow\quad V_a(\sigma)/\beta(\sigma)\in\ker p.
$$
The last equation becomes $t/n(\pi(a))\in\ker o$ by $D.g(p(a))=o(n(\pi(a)))$. Conversely, these two tests give the boundary of $(1,p(a))$ directly.

## Choosing the central factor

Let $r=t/n(\pi(a))$. In `central_lift`, the kernel description applied to $r^{-1}$ gives a point $y$ of `rational` with $n(y)=r^{-1}$. The factorization hypothesis gives $y=\pi(b)z$ with $b\in\ker p$ and $z\in Z$. Set $a'=a/b$. Then $p(a')=p(a)$, so the middle equation still holds, and
$$
\frac{t}{n(\pi(a'))}=r\,n(\pi(b))=n(z)^{-1}.
$$
Applying $\iota$ yields $\theta(z)/z$ by `Presentation.twist`. In the intended application `rational` refers to points over $\bar F$ inside the adelic group.

## The cochain and its differential

The orbit map $\sigma\mapsto\sigma(a')$ is locally constant by hypothesis. Thus $A=\beta/V_{a'}$ is locally constant, and its values lie in $\ker p$ by inversion of the middle test. The middle cycle equation for the second cycle gives $p(\beta(\sigma\tau))=\sigma(p(\beta(\tau)))p(\beta(\sigma))$, so $\partial\beta$ also takes values in $\ker p$.

For $\partial f(\sigma,\tau)=f(\sigma)\sigma(f(\tau))/f(\sigma\tau)$, `diff_div` proves that the differential respects division. The cochain $\sigma\mapsto\sigma(a')/a'$ has differential one by the action law. Dividing $V$ by this cochain gives $V_{a'}$, hence `diff_adjust` gives $\partial V_{a'}=\partial V$. It follows that
$$
\partial A=\frac{\partial\beta}{\partial V}.
$$
The further centralizer and nonabelian descent arguments are separate from these torus identities.
