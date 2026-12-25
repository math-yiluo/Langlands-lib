# The normalized first factor on a local product

`twistedBox` proves `TwistedBoxStatement` at the universe levels of the statement. As in the statement, write
$$q(x,h)=g(x)\,\iota(h)\,\theta(g(x))^{-1}.$$

## Choice of the neighborhood and of the test

Choose a product neighborhood $W_0\times O$ of $(0,1)$ inside the source of $r$ and put $W=W_0\cap U$, where $U$ is the neighborhood of zero on which $x\mapsto g(x)\theta(g(x))^{-1}$ is injective. Let $A\subseteq W$ be nonempty, compact and open, and let $b$ be a Schwartz–Bruhat test on $H$.

By `Distribution.RenardEssentialProducts.exists_biInvariant` there is a compact open subgroup $K$ of $H$ under which $b$ is invariant on the left and on the right. By `HarmonicAnalysis.exists_compact_clopen` there is a compact open neighborhood $B$ of $1$ contained in $O\cap K$. Then $A\times B$ lies in the source of $r$, and the set $J=r(A\times B)$ is nonempty, compact and open; on it, $a\in J$ exactly when $a=g(x)\iota(k)$ with $x\in A$ and $k\in B$. Put
$$u=d\,1_J,\qquad d=\Bigl(\int 1_J\,d\mu\Bigr)^{-1},$$
where the integral is nonzero by `Distribution.RenardHaar.ofMeasure_characteristic_ne_zero`. Then $u$ has integral one. The scalar is
$$c=\delta^{-1}\,\nu(B)\,d,$$
which is nonzero because $\delta\neq0$, $B$ is a nonempty open set of finite Haar measure, and $d\neq0$.

## The fibers over $A$

For $x\in A$ and $j\in H$ one has $g(x)\iota(j)\in J$ if and only if $j\in B$. Indeed, suppose $g(x)\iota(j)=g(y)\iota(k)$ with $y\in A$ and $k\in B$. Since $\theta$ fixes $\iota(H)$, the map $a\mapsto a\theta(a)^{-1}$ is unchanged by right multiplication by elements of $\iota(H)$, so $g(y)\theta(g(y))^{-1}=g(x)\theta(g(x))^{-1}$. Injectivity on $U$ gives $y=x$, then left cancellation and injectivity of $\iota$ give $j=k\in B$.

## The value formula

Let $x\in A$ and $h\in V$. By the integral formula of `TwistedFibers`,
$$P(u,b)(q(x,h))=\delta^{-1}\int_H u(g(x)\iota(j))\,b(j^{-1}hj)\,d\nu(j).$$
By the description of the fibers, the integrand is $d\,1_B(j)\,b(j^{-1}hj)$, and for $j\in B\subseteq K$ bi-invariance gives $b(j^{-1}hj)=b(h)$. The integral is therefore $\nu(B)\,d\,b(h)$, and $P(u,b)(q(x,h))=c\,b(h)$.

## The support

Let $y$ be a point where $P(u,b)$ does not vanish. The support assertion of `TwistedFibers` writes $y=a\,\iota(z)\,\theta(a)^{-1}$ with $u(a)\ne0$ and $b(z)\neq0$. Then $a\in J$, so $a=g(x)\iota(k)$ with $x\in A$ and $k\in B$. Since $\theta$ fixes $\iota(k)$,
$$y=g(x)\,\iota(kzk^{-1})\,\theta(g(x))^{-1}=q(x,kzk^{-1}),$$
and bi-invariance under $K\ni k$ gives $b(kzk^{-1})=b(z)\neq0$. Hence $y\in q(A\times\operatorname{supp}b)$.
