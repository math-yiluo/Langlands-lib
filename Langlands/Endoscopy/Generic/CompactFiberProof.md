# The compact image and the mass of a weighted tensor

The module proves `CompactFiberStatement` as `compactFiber`, at the universe levels of the statement. Write $q(g,m)=g\,\iota(m)\,\theta(g)^{-1}$, $A(y)=a\,y\,\theta(a)^{-1}$, $K$ and $L$ for the subgroups of the compact types $C$ and $c$, and $M=q(J\times L)$ for the compact image.

## Auxiliary facts

`pos` records that a compact open subgroup has finite positive Haar measure, so its real measure is a nonzero complex number. `support_indicator` records that the support of `subgroupIndicator J` lies in $J$.

`on_fiber` evaluates a push on the compact image. Let $u$ be supported in $J$, let $y=q(g,m)$ with $g\in J$, $m\in L$, and suppose $u(g')\,b(m')=z$ whenever $g'\in J$, $m'\in L$ and $q(g',m')=y$. The fiber formula of `TwistedFibers` at $(g,m)$, valid since $L\subset V$, gives $P(u,b)(y)=\delta^{-1}\int_H u(g\,\iota(j))\,b(j^{-1}mj)\,d\nu(j)$. If $j\notin L$ then $\iota(j)\notin J$, so $g\,\iota(j)\notin J$ and the integrand vanishes. If $j\in L$ the pair $(g\,\iota(j),j^{-1}mj)$ lies in $J\times L$ and maps to $y$ under $q$, because $\theta$ fixes $\iota(j)$, so the integrand is $z$. Hence
$$ P(u,b)(y)=\delta^{-1}\,\nu(L)\,z . $$

`mass` evaluates the adjoint identity `IsTwistedPush` for the two subgroup indicators $\mathbf 1_J$, $\mathbf 1_L$ against a test $k$ equal to one on $M$: since $L\subset V$, the double integral is $\mu(J)\,\nu(L)$.

## The compact image

The inclusion $M\subset A^{-1}(K)$ is a hypothesis. The support clause of `TwistedFibers` puts the support of $P(u,b)$ in $M$ whenever $u$ is supported in $J$ and $b$ in $L$.

For the reverse inclusion let $W$ be the support of $P(\mathbf 1_J,\mathbf 1_L)$, a clopen subset of $M$. By `on_fiber` with $z=1$, this push equals $\delta^{-1}\nu(L)$ on $W$. Pairing it with $k=\mathbf 1_K\circ A$, which is one on $M$, `mass` gives
$$ \mu(W)\,\delta^{-1}\nu(L)=\mu(J)\,\nu(L). $$
Since $\mu(K)=\delta\mu(J)$ is nonzero, $\delta\ne0$. Cancelling $\nu(L)$ then gives $\mu(W)=\delta\mu(J)=\mu(K)$. The map $A$ is a left translation followed by a right translation, so it preserves $\mu$, and $\mu(A^{-1}(K))=\mu(K)$ is finite. Thus the open set $A^{-1}(K)\setminus W$ has measure zero, and it is empty because nonempty open sets have positive Haar measure. Hence $A^{-1}(K)\subset W\subset M$, and together with the hypothesis this is the first conclusion.

## The weighted test

Given the locally constant weight $w$, put
$$ v=\mu(J)^{-1}\,\mathbf 1_J\,w . $$
It is locally constant with compact support, and $\int v\,d\mu=\mu(J)^{-1}\int_J w\,d\mu$ is the asserted mass. It remains to show $P(v,c.f)(y)=C.f(A(y))$ for every $y$.

If $A(y)\in K$, then $y\in M$ by the first part. On the fiber over $y$, with $g\in J$, $m\in L$ and $q(g,m)=y$, the definition of a compact type gives $c.f(m)=\nu(L)^{-1}\eta_c(m)^{-1}$, and the weight relation gives $w(g)\,\eta_c(m)^{-1}=\eta_C(A(y))^{-1}$. So
$$ v(g)\,c.f(m)=\mu(J)^{-1}\,\nu(L)^{-1}\,\eta_C(A(y))^{-1} $$
is constant on the fiber. By `on_fiber`,
$$ P(v,c.f)(y)=\delta^{-1}\mu(J)^{-1}\eta_C(A(y))^{-1}=\mu(K)^{-1}\eta_C(A(y))^{-1}=C.f(A(y)). $$
If $A(y)\notin K$, then $C.f(A(y))=0$. The support of $P(v,c.f)$ lies in $M\subset A^{-1}(K)$, because $v$ is supported in $J$ and $c.f$ in $L$. Hence $P(v,c.f)(y)=0$ as well.
