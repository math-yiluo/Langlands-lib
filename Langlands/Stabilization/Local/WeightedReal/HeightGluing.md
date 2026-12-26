# Gluing the maps defined by compact height cutoffs

`HeightGluingStatement` gives the analytic implication used after (4) in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.2, pp. 472–473. The almost compact spaces and quotient presentation are those on pp. 468–469. In the application the index records a tempered representation and a height, and $p$ projects the Levi height to the ambient height. The implication concerns linear forms at heights and does not identify them with any particular characters.

Take Hausdorff smooth manifolds $X,Y$ modelled on finite-dimensional real normed spaces, with $Y$ second countable. Let $H:X\to B$ and $F:Y\to A$ be smooth heights in finite-dimensional real normed spaces and let $p:A\to B$ be continuous. For a closed complex subspace $K$ of the compact tests on $Y$ preserved by multiplication by $b\circ F$, write $Q$ for the compact test quotient and $M_b$ for the induced multiplier. Here and below $b,c$ are smooth compactly supported complex functions on $A,B$ respectively. The almost compact target $Z$ is the quotient of the almost compact tests on $Y$ by the tests whose every cutoff lies in $K$. Write $e_b$ for the resulting cutoff $Z\to Q$. Use `testTopology` on compact tests, the topology induced by all cutoffs on almost compact tests, and quotient topologies.

Suppose the continuous linear forms $I_i$ separate points of $Q$. Let $J_i$ be linear forms on compact tests on $X$. For prescribed $y_i\in A$ assume
$$
 I_i(M_b u)=b(y_i)I_i(u),\qquad J_i((c\circ H)f)=c(p(y_i))J_i(f).
$$
Suppose for every $b$ there is a given continuous complex linear map $T_b:C_c^\infty(X)\to Q$ satisfying the identity of (4),
$$
 I_i(T_b f)=b(y_i)J_i(f).
$$
All products here are bilinear, with measures fixed as on p. 468. Neither compatibility between the $T_b$ nor continuity of the $J_i$ is required as an additional hypothesis.

There are continuous linear forms $U_i$ on $Z$ and $W_i$ on almost compact tests on $X$ characterized by
$$
 I_i(e_b z)=b(y_i)U_i(z),\qquad J_i((c\circ H)f)=c(p(y_i))W_i(f).
$$
The $U_i$ separate points. There is a unique continuous complex linear map $L$ from almost compact tests on $X$ to $Z$ with $U_i(Lf)=W_i(f)$ for all $i,f$. For compact $f$ one has $e_b(Lf)=T_b f$. For almost compact $f$ one has
$$
 e_b(Lf)=T_b((c\circ H)f)
$$
for **every** $c$ equal to one on $p(\operatorname{supp} b)$. The support is the closed support `tsupport`. The projected height condition gives the same right hand side for all such choices by separation. This formulation uses the cutoff identities to construct the extended forms together with the map. It does not assert the existence of the initial compact maps or the separating character theorem.
