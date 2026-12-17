# Conjugation after changing the transporter

`Langlands.Ngo.Counting.inertiaTransport` proves `InertiaTransportStatement`, a compatibility for the orbit comparison in Ngô §§1.5.1, 1.7 and 8.2.4–6.

For transporters $p,q$ to the same endpoint, $q^{-1}p$ lies in the stabilizer of the starting point. If this stabilizer is commutative, commuting $q^{-1}p$ past any element $a$ of the stabilizer gives $pap^{-1}=qaq^{-1}$. This is `same_conjugation`.

For $b$ carrying $x$ to a rational point, map its locally constant stabilizer cocycle to $A$ via $\iota$. Pull a trivialization on $I$ back by $\iota^{-1}$ to obtain $c\in B_x$ with $b^{-1}i(b)=c\,i(c)^{-1}$ on $I$. Hence $u=bc$ is inertia-fixed and carries $x$ to $bx$. The endpoint hypothesis applied to $u$ gives the forward implication of the orbit criterion. Conversely, an inertia-fixed witness on the loop side gives a transporter in $B$ by the same hypothesis.

Restrict $E^{-1}$ to $Q_y$. The agreement of $E$ with $J$ and the endpoint hypothesis at $x$ put its image in $B_x$, giving $\kappa$. As $B_x\simeq A$ is commutative, `same_conjugation` replaces $b$ by $u$ in $d=b\kappa(a)b^{-1}$. On applying $J$ one gets $E(d)=J(u)aJ(u)^{-1}$. Apply `same_conjugation` again in $G$ to replace $J(u)$ by $g$.
