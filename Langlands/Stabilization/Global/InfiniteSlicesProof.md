# Proof of closure under products of infinite slices

The theorem `Langlands.Stabilization.Global.infiniteSlices` proves [the infinite slice statement](InfiniteSlices.md), `InfiniteSlicesStatement`. As in the statement, the slice criterion `PlaceTestsStatement` of [PlaceTests](PlaceTests.md) is a hypothesis, and it is used only in the last step. The application is to the pointwise product in Arthur §3.5, p. 163, (3.5.12), and Mok §4.3, p. 99, (4.3.31); the valuation in Arthur §5.4, p. 285, (5.4.1)(c), or Mok §6.4, p. 178, (6.4.1)(c), may be infinite. The route below is the one implemented in Lean.

Fix an infinite place $w$ and write $[x,y]$ for `splice (.inl w) x y`, the point with the $w$ coordinate of $x$ and all other coordinates of $y$. Comparing coordinates place by place gives the identities used throughout: $[x,y]$ is continuous in the pair, $[xa,yb]=[x,y][a,b]$, $[x,x]=x$, $[[t,y],[x,t]]=t$, $[a^{-1},b^{-1}]=[a,b]^{-1}$, and the finite part of $[x,y]$ is the finite part of $y$. For a finite adelic point $k$ one has $[k,1]=1$ and $[1,k]=k$.

## Maximal compact subgroups

Restricting $[\cdot,\cdot]$ to two infinite points and taking the infinite part gives a continuous homomorphism $m$ from pairs of infinite points to infinite points. The image of $K\times K$ under $m$ is a compact subgroup, and it contains $K$ because $m(k,k)=k$. If $K$ is maximal compact (`Langlands.CompactIwasawa.IsMaximalCompact`), this image equals $K$, which is `CompactAt`.

## The product is a symmetric Hecke test

Assume the separation conditions `Separated` at $w$ and `CompactAt`. Let $f,g$ be symmetric Hecke tests and put $h(t)=f([t,y])\,g([x,t])$, the function `sliceProduct`.

*Smoothness.* $h$ is continuous. The open right finite level of $g$ from its smoothness also fixes $h$, since a finite point $k$ satisfies $[tk,y]=[t,y]$ and $[x,tk]=[x,t]k$. Along a plot $p$ in the infinite slice over a finite point $b$, the arguments $[p,y]$ and $[x,p]$ have constant finite parts. For a regular function $a$ on $G$, evaluating $a$ on the infinite part of $[p,q]$ gives
$$
e_w\,a(p_\infty)+(1-e_w)\,a(q_\infty),
$$
where $e_w$ is the idempotent of the infinite adeles supported at $w$. In the real coordinates of the mixed space, multiplication by a fixed element is continuous and real linear, so both infinite parts are again plots. The smoothness of $f$ and $g$ on these plots and smooth multiplication into $\mathbb C$ give the smoothness of $h$ on $p$.

*Compact support modulo the centre.* If $f$ vanishes outside $C\cdot X$ and $g$ outside $J\cdot X$, then $h$ vanishes outside $[C,J]\cdot X$. Indeed $t=[[t,y],[x,t]]$, and `Separated` puts $[z,z']$ in $X$ for $z,z'\in X$. The set $[C,J]$ is the continuous image of $C\times J$, so it is compact.

*Central character.* For $z\in X$, the elements $[z,1]$ and $[1,z]$ lie in $X$ and $[z,1][1,z]=z$. Hence the central factors of $f$ and $g$ multiply to the single factor $\chi(z)^{-1}$.

*Symmetries.* A local symmetry at $w$ changes only the first argument $[t,y]$, where $f$ absorbs it. A symmetry at another place changes only the second argument $[x,t]$, where $g$ absorbs it.

*Bound.* By `CompactAt`, the maps $r(k)=[k,1]_\infty$ and $s(k)=[1,k]_\infty$ send $K$ to $K$. Let $P$ be the product of submodules of the pullbacks of the coefficient spaces of $b$ and $c$ along $r$ and $s$. It is finite dimensional, since the pullbacks and their product are finitely generated. The left translates of $h$ by $K$ lie in $P$ by $[k^{-1}t,y]=[k,1]^{-1}[t,y]$ and $[x,k^{-1}t]=[1,k]^{-1}[x,t]$. The twisted right translates lie in $P$ by the same identities and the compatibility $\theta([u,u'])=[\theta(u),\theta(u')]$ from `Separated`. For a finite point $k$ in the level of $c$, the identities $[k,1]=1$ and $[1,k]=k$ show that both finite translation conditions of $h$ come from those of $g$. The bound $d$ with coefficient space $P$ and the level of $c$ depends only on $b$ and $c$, not on $f$, $g$, $x$ or $y$, and it has $d.\mathrm{level}=c.\mathrm{level}$.

## Closure of the slice spans

Let $\iota$ place a point of $G(F_w)$ at $w$. For $x\in G(F_w)$ and an adelic point $y$ trivial at $w$, the product `multiplyAt` of the slices $a\mapsto f(\iota(a)\,y)$ and $b\mapsto g(\iota(x)\,b)$ equals $h$ for the points $\iota(x)$ and $y$, because $[t,y]=\iota(t_w)\,y$ and $[\iota(x),t]$ is $\iota(x)$ times the part of $t$ away from $w$. So every product of two slices lies in the symmetric Hecke space, and the first part of `PlaceTestsStatement` turns this into `Splits` at $w$. The uniform bound of the second assertion is the bound $d$ above.
