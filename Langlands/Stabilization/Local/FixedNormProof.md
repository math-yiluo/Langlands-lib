# The norm image in a dual torus quotient

`FixedNorm.norm_image` proves `FixedNorm.Statement`. Let a finite group
$\Gamma$ act on a based root datum through $\sigma$. Let
$\widehat T=\operatorname{Hom}(Y,\mathbb C^\times)$ be the dual torus of
the cocharacter lattice $Y$, carrying the topology of pointwise evaluation.
Let $N=A^\perp$ be an invariant subgroup cut out by an additive subgroup
$A\le Y$, and let $p:\widehat T\to\widehat T/N$ be the quotient map. The
theorem says that the connected component of $1$ in the fixed set
$(\widehat T/N)^\Gamma$ is the set of the points
$p\bigl(\prod_{g\in\Gamma}g(t)\bigr)$ with $t\in\widehat T$. This is the
connected component argument for the comparison in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1251–1252.

Write $\operatorname{tr}=\sum_{g\in\Gamma}\sigma(g)$ for the trace
endomorphism of $Y$, written multiplicatively as `traceY`. The lemma
`product_apply` computes the norm by
$\bigl(\prod_g g(t)\bigr)(y)=t(\operatorname{tr}y)$. Hence each
evaluation of the norm is an evaluation of $t$, and `continuous_product`
shows that the norm map is continuous.

## Projected norms lie in the identity component

By `product_fixed` the norm is fixed by every $g\in\Gamma$, because
multiplication by $g$ permutes the factors of the product. Now fix
$t\in\widehat T$ for `product_component`. The lattice $Y$ is torsion free,
so the lemma `exists_additive_log` of
`Langlands.Endoscopy.LocalDuality.ComponentsProof` gives an additive map
$l:Y\to\mathbb C$ with $\exp(l(y))=t(y)$ for all $y$. The characters
$f(z)=\exp(z\,l(\cdot))$ with $z\in\mathbb C$ depend continuously on $z$,
and $f(0)=1$, $f(1)=t$. So $z\mapsto p\bigl(\prod_g g(f(z))\bigr)$ is a
continuous map from the connected space $\mathbb C$ into the fixed set.
Its image is connected and contains $1$, so it lies in the component of
$1$. It also contains the projected norm of $t$.

## The identity component consists of projected norms

The lemma `trace_kernel` takes $y\in Y$ with $s(y)=1$ for every $s\in N$
and with $\operatorname{tr}y=0$. Evaluation at $y$ then descends to a
continuous homomorphism $e:\widehat T/N\to\mathbb C^\times$. Let $p(a)$
be a fixed point. Then $(g a)(y)=a(y)$ for every $g$, and so
$$
1=a(\operatorname{tr}y)=\prod_{g\in\Gamma}(g a)(y)=a(y)^{|\Gamma|}.
$$
Thus $e$ maps the fixed set into the finite group of $|\Gamma|$-th roots of
unity. The image of the identity component under $e$ is preconnected and
finite. It is therefore a single point, namely $e(1)=1$. Consequently any
representative $t$ of a point of the identity component has $t(y)=1$.

For `norm_image` let $p(t)$ lie in the identity component. Every $y\in A$
satisfies $s(y)=1$ for $s\in N=A^\perp$. So by `trace_kernel` the
restriction of $t$ to $A$ is trivial on the kernel of the restriction of
$\operatorname{tr}$ to $A$. The lemma `extend` factors this restriction
through $\operatorname{tr}(A)\le Y$. It then extends the resulting
character of $\operatorname{tr}(A)$ to all of $Y$ by
`Topology.exists_complex_character_extension`, which rests on the
divisibility of $\mathbb C^\times$. The result is a point
$s\in\widehat T$ with $s(\operatorname{tr}y)=t(y)$ for all $y\in A$. By
`product_apply` the norm of $s$ agrees with $t$ on $A$. Their quotient
therefore lies in $A^\perp=N$, which gives
$p(t)=p\bigl(\prod_g g(s)\bigr)$.
