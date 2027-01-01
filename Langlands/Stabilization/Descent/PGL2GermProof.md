# Positive scalar averages and the local germ at a projective involution

`Langlands.Stabilization.Descent.pgl2Germ` proves `PGL2GermStatement` from
`PGL2Germ`. The argument below constructs the tests directly in the matrix
model of `PGL2Involution`. It uses a single matrix bump in the projective
chart and proves continuity by controlling the support on the product of
the scalar group and the neutral quotient.

## The quotient and the parameter

Let $k=\mathbb R$ or $\mathbb Q_p$, let $G=\mathrm{GL}_2(k)$ and put
$$
 M=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad A_t=tI+M,\qquad
 H=Z_G(M),\qquad Q=H\backslash G.
$$
Write $[g]$ for projective image and $T$ for the image of $H$. Every element
in the kernel of projectivization commutes with $M$, so the inverse image
of $T$ is $H$. Consequently the relation $g'g^{-1}\in H$ is equivalent to
$[g'][g]^{-1}\in T$. Surjectivity of projectivization now gives the
bijection $Q\simeq T\backslash\mathrm{PGL}_2(k)$ in `cosets`.

Commuting with $M$ forces a matrix to have shape $aI+bM$. At $M$ the
coordinate $b$ is one. Thus near $M$ in $H$, $b$ is nonzero and $t=a/b$
approaches zero. Factoring out $b$ gives the class of $A_t$. Conversely,
$A_t$ commutes with $M$ and $\det A_t=1+t^2$ is nonzero near zero. This
proves the two neighbourhood assertions of `chart`.

For $q=Hg$ put $Y(q)=g^{-1}Mg$. The centralizer relation gives independence
of the representative, and the quotient topology gives continuity. The
identity $g^{-1}A_tg=tI+Y(q)$ then gives `orbit_mk` for every allowed $t$.
The quotient here keeps the neutral centralizer downstairs throughout.

## Two bumps and their scalar average

Write $d(X)$ for the lower left entry of $X$ and $N(X)=d(X)^{-1}X$, with
$N(X)=0$ when $d(X)=0$. Choose nonnegative continuous bumps $r$ on $k$ and
$B$ on the matrix space, each with compact closed support, satisfying
$$
 r(1)=B(M)=1,\qquad 0\notin\operatorname{tsupp}r,\qquad
 \operatorname{tsupp}B\subseteq\{X:\det X\ne0,\ d(X)\ne0\}.
$$
Here $\operatorname{tsupp}$ is the closure of the nonzero set. Over the reals
`realBump` uses `exists_contDiff_tsupport_subset` for smooth bumps in finite
dimension. Over $\mathbb Q_p$, `finiteBump` uses the indicator of a clopen
neighbourhood contained in the desired open set and in a compact
neighbourhood. This works in both the field and the matrix space.

Set $\varphi(X)=r(d(X))B(N(X))$. This is continuous on the whole matrix
space since $r$ vanishes near zero. Its support lies in the compact set
$$
 K=\{uZ:u\in\operatorname{tsupp}r,\ Z\in\operatorname{tsupp}B\}.
$$
Every matrix in $K$ is invertible and has nonzero lower left entry. The
embedding of $G$ in the matrix space therefore gives compact support in
$G$. Also $\varphi(M)=1$.

The factor $B\circ N$ itself is smooth on real invertible matrices, or
locally constant on the $p$-adic group. Off $d=0$ this follows by
composition. For the boundary, `norm_zero_near` projects the closed set
$$
 \{(X,Z):Z\in\operatorname{tsupp} B,\ X=d(X)Z\}
$$
onto the $X$ coordinate. The projection is closed by compactness of the
second factor. It contains every $X$ with $B(N(X))\ne0$, since $B(0)=0$.
On $d=0$ this projection can contain only the zero matrix. Thus at each
invertible matrix on the boundary, the factor vanishes on a neighbourhood.
Multiplication by $r\circ d$ preserves the asserted regularity.

For the specified scalar Haar measure $dc$, write $m=\int_{k^\times}r(c)\,dc$.
Compact support away from zero gives integrability on the units. Continuity,
nonnegativity and $r(1)=1$ imply $m>0$. Since $N(cg)=N(g)$ for every scalar
unit, `descends` defines $f([g])=mB(N(g))$. If $d(g)\ne0$, Haar invariance
under multiplication by $d(g)$ gives integrability and
$$
 \int_{k^\times}\varphi(cg)\,dc=m B(N(g)).
$$
If $d(g)=0$ both sides vanish. This proves `scalarAverage`. The pullback of
$f$ has the regularity proved above and $f([M])=m$. For any class where $f$
is nonzero, $N(g)$ is an invertible representative in $\operatorname{tsupp}B$,
which gives the compact set of representatives in `reps`.

## Joint support and the limit

The key point of `uniformSupport` is to control the possible pairs $(c,q)$
for which $X=c(tI+Y(q))$ lies in $K$. Restrict $t$ to a compact neighbourhood
$U$ of zero on which $1+t^2\ne0$. Then
$$
 c^2=\frac{\det X}{1+t^2}
$$
lies in a compact subset of $k$ avoiding zero, the image of $K\times U$.
Its inverse image under squaring is closed and bounded in $k$, hence compact
by properness. It avoids zero, giving a compact set $C$ in $k^\times$.
Consequently $Y(q)$ lies in the compact image of $K\times C\times U$ under
$(X,c,t)\mapsto c^{-1}X-tI$. Every matrix in this image has nonzero lower
left entry.

For any such matrix $Y$ the frame $b(Y)$ with columns $e_1,Ye_1$ has
determinant $d(Y)$. For $Y=Y(q)$ one has $Y^2=-I$, whence $Yb(Y)=b(Y)M$.
Thus $gb(Y)\in H$ and $q=Hb(Y)^{-1}$ by `frame_eq`. Taking frames, inverting
and projecting gives a compact set of possible cosets. Its product with $C$
contains the supports of all the nearby integrands.

For the given measure $\nu$ on $Q$, `productIntegral` takes
$$
 J(t)=\int_{k^\times\times Q}\varphi\big(c(tI+Y(q))\big)\,d(dc\times\nu)(c,q).
$$
The integrand is jointly continuous, and the common compact support in the
integration variables gives integrability near zero and continuity at zero by
`continuousOn_integral_of_compact_support`. The centralizer is closed and
the quotient map is open, so $Q$ is Hausdorff, locally compact and second
countable. With the Borel measures of the statement, both factors are
σ-finite, and the product is finite on compact sets and positive on nonempty
opens. At $t=0$ the nonnegative integrand is one at $(1,H)$, giving $J(0)>0$.

Finally `assemble` applies Fubini in both orders. Integrating in $c$ first
recovers the integrable function $q\mapsto f([tI+Y(q)])$ by `scalarAverage`.
Integrating in $q$ first gives the other iterated integral with the same
$dc$ and $\nu$. Both equal $J(t)$ near zero. The square root of
$\|4/(1+t^2)\|$ is continuous at zero with value $\|2\|$, so multiplying
limits gives $\|2\|J(0)$ at every place, including $p=2$.
