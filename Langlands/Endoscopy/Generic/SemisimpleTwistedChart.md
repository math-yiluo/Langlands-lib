# Transverse charts at twisted semisimple points

`SemisimpleTwistedChartStatement` is an internal geometric formulation for descent at a semisimple point. It combines the mixed translation estimate of `Endoscopy.Generic.TwistedMixed` with a local product neighborhood adapted to averaging under twisted conjugation. The motivation is to use the moving and fixed spaces of the twisted adjoint differential as coordinates. The formulation asks for spaces and maps with the properties below and leaves their construction open. In particular it makes no assertion about distributions.

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ a connected reductive affine group over $F$ with the affineness and local finite type instances in the statement. Let $\alpha$ be an automorphism of finite geometric outer order. Write $H=G(F)$, $\theta=\alpha(F)$ and $R_k(a)=ka\theta(k)^{-1}$. Fix $s\in H$ at which `adjointDifferential α s` is semisimple, a Haar measure $dg$ on $H$ and any neighborhood $O$ of the identity.

## Linear data and coordinates

The assertion asks for finite-dimensional $F$-spaces $X,Y$ with their module topologies and Borel spaces, where $Y$ is a Lie algebra with central radical. The product carries a linear $H$-action, continuous for each fixed element of $H$. There are symmetric nondegenerate bilinear forms $B$ on the product and $\beta$ on $Y$. The former is $H$-invariant, the latter Lie-invariant, and $B(v,(0,y))=\beta(v_2,y)$. A continuous invariant map $\chi$ into a Hausdorff space satisfies

$$
\chi(0,y)=\chi(0,0)\quad\Longrightarrow\quad y=0\quad\text{or}\quad
(h,y,w)\text{ is an }\mathfrak{sl}_2\text{-triple for some }h,w\in Y.
$$

There are open partial homeomorphisms $q,e:X\times Y\to H$ satisfying `MixedTranslation F q e`. Both send zero to the identity. The mixed estimate controls the change in $q$-coordinates from right translation by $e$ of a small scalar multiple of a vector, uniformly on compact sets of vectors, with either endpoint near the identity. Also $e(k\cdot v)=k e(v) k^{-1}$ whenever both arguments lie in its source.

## Compact product neighborhood

Set $Q(v)=s q(v)$. There are additive Haar measures $dx,dy$, compact open neighborhoods $U,V$ of zero with $U\times V$ in the source of $q$, and a compact open subgroup $P\subseteq O$. `CompactTwistedBox` imposes the following conditions.

* The pushforward by $Q$ of the product of the restrictions of $dx,dy$ to $U,V$ equals the restriction of $dg$ to $Q(U\times V)$.
* For each $m\in U$ there is a single $k\in P$ with $R_k Q(0,y)=Q(m,y)$ for all $y\in V$.
* There are continuous maps $\pi:P\to X$ and $\tau:P\to P$ and a right-invariant probability $\nu$ on $P$. The map $\pi$ takes values in $U$ and pushes $\nu$ to $dx|_U$. For every $p\in P$, $m\in U$ and $y\in V$ there are $m'\in U,y'\in V$ with
  $$
  R_{\tau(p)} Q(m,y)=Q(m',y'),\qquad R_p Q(0,y)=Q(\pi(p),y').
  $$
  This condition expresses the common transverse coordinate needed when averaging tests. A motivating decomposition is a moving representative times an element of the twisted stabilizer. The equations alone are required.

## Transport of moving fibers

For $k\in H$ and a map $g:Y\to Y$, `TransportsFibers` on $V_0$ means $V_0\subseteq V$, $g(V_0)\subseteq V$ and there exist nonempty compact open $A,A'\subseteq U$ with $dx(A)=dx(A')$ such that

$$
R_k Q(A\times\{y\})=Q(A'\times\{g y\})\qquad(y\in V_0).
$$

The statement requires this transport for two families of Lie automorphisms.

* On one neighborhood $V_0$ of zero, for each sufficiently small $x\in Y$ there are $k\in P$ and $g$ giving the transport, with the series for $\exp(\operatorname{ad}x)y$ summing to $g y$ for every $y$.
* For each $\mathfrak{sl}_2$-triple $(h,z,w)$ and $t\in F^\times$ there are $k\in H$, $g$ and a neighborhood $V_0$ of zero giving the transport. On every integer weight space $[h,y]=m y$ one has $g y=t^m y$.

The sets $A,A'$ may depend on the transport. Their equal volume is designed to cancel the moving measure in the covariance of a descended distribution.
