# Comparing the two conjugation charts on points

`ScalarPoints.chart_pairing` compares the integral pairings obtained by two ways of transporting a cocharacter from the centralizer to a chosen reference torus. The charts need only carry the two base vectors to corresponding geometric vectors. Their conjugating points can be chosen separately.

## Cancellation of the adjustment

Let $i:M_E\simeq N$ induce $f:M(K)\to N(L)$ via an $F$-isomorphism $j:K\simeq L$ over $E/F$. Suppose $y=n\cdot i_*x$ for $n\in N(E)$, where $x,y$ are rational Lie vectors. Write $r:T\to M$, $s:U\to N$ for maps of commutative groups, with $s$ representing the centralizer of $y$. Let $a:T_E\simeq U$ respect these maps over $\operatorname{Int}(n)\circ i$, and write $a_*$ for its map on geometric points.

Take $g\in M(K)$ and $h\in N(L)$ with $f(g)\cdot i_*x=h\cdot y$ over $L$. Write $p$ for the image of $n$ in $N(L)$. Then $h$ and $f(g)p^{-1}$ have the same action on $y$. Their relative element belongs to the stabilizer of $y$, which is commutative by its identification with $U(L)$. Hence their conjugations agree on $s(U(L))$. Since $s(a_*t)=pf(r(t))p^{-1}$, cancellation gives
$$
hs(a_*t)h^{-1}=f(gr(t)g^{-1}).
$$
This is `conjugation_transport`.

## Detection in the reference torus

Suppose conjugation by $g,h$ induces charts $c:T_K\simeq V_K$ and $c':U_L\simeq W_L$ via maps $v:V\to M$ and $w:W\to N$ with $w$ monic on the underlying spaces over the base. Suppose $d:V_E\simeq W$ respects $v,w$ over $i$. Evaluating the chart identities on cocharacter values and cancelling $w$ in the preceding equation proves `chart_point`.

Let $P$ be a common infinite intermediate field over $E$, with embeddings in $K,L$ compatible with $j$. Regard $L$ as a $K$-algebra via $j$. For $\nu$ over $P$ in $T$, consider
$$
d_L\circ (c\circ\nu_K)_L,\qquad c'\circ(a_P\circ\nu)_L.
$$
The first expression uses `geometricCocharacter` to extend a geometric cocharacter and identify the two reference tori. The comparison on points and the two scalar transport formulas for units show that these cocharacters of $W_L$ agree on every element of $P^\times$. By `pairing_of_atUnit` their integer pairings with each character of $W_L$ are therefore equal.
