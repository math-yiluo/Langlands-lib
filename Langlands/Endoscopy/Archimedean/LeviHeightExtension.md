# Extension of a real twisted Levi height

`LeviHeightExtensionStatement` gives the extension rule in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, p. 427, and its compatibility with the projection and covariance of pp. 425–426. The argument applies to any base twisted Levi carrying the prescribed height. It needs no minimality assumption.

Work over $\mathbb R$ with an ambient twist of finite geometric outer order. Suppose that the twisted Levi space $A$ is contained in $B$ on every test scheme. Choose split centers $C,D$ for their restricted twists. `IsLeviProjection` means that the linear map $P$ from $C$-parameters to $D$-parameters satisfies the invariant character prescription for an inclusion of ordinary Levis over the ambient group. There is exactly one such $P$.

Write $[x]_A=i_A(x)z_A$ for `leviPoint A x` and similarly for $B$. Let $a,b$ be the respective real group heights. For every $F$ with $F(xy)=a(x)+F(y)$ there is a unique function $K$ satisfying `ExtendsLeviHeight`, namely the two conditions
$$
 K(xy)=b(x)+K(y),\qquad K(z)=P F(x)\quad\text{if }[z]_B=[x]_A.
$$
The value at the point $z_A$ determines $K$ by left translation. These formulas allow the two origins to be chosen independently.

Let $Q,R$ be the maps to the same ambient split parameter space for $B,A$ respectively. Then $QP=R$. If $R F(x)=c+h([x]_A)$ for an ambient group height $h$ and constant $c$, then $Q K(z)=c+h([z]_B)$.

Finally suppose $g$ normalizes $A$ and transports $B$ to $B'$ containing $A$. Let $p,q$ be the linear parameter maps of the two transports and $P'$ the projection from $A$ to $B'$. Then $qP=P'p$. If $F$ transforms by $p$ under twisted conjugation by $g$, any extensions $K,K'$ using the corresponding group heights and projections transform by $q$ under the same conjugation. The linear identity comes from the commuting square of inclusions and conjugation. For the space identity it suffices to check the point $z_A$ and use equivariance for translations by the ordinary Levi.
