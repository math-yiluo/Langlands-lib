# Geometric transport of the source torus of a Levi norm

For a twisted Levi space $A$ in $G$ over a field $F$, choose an adapted
pinning $p$ over an algebraic closure and pinning data $q,d$ for its Levi
$M$ and $G$. In all these data the maximal tori and their inclusions are
defined over $F$. The chambers and root vectors may be geometric.

`LeviTorusTransportStatement` asserts that the map `p.push d q` on
cocharacters is induced by an isomorphism $s:T_q\to T_d$ over the
algebraic closure. There is a geometric point $x$ of $G$ such that
$$
  \operatorname{Int}(x)\circ i\circ j_q = j_d\circ s,
$$
where $i$ is the geometric Levi inclusion and $j_q,j_d$ are the geometric
torus inclusions. On geometric points this reads
$i(j_q(t))=x^{-1}j_d(s(t))x$ for every $t$. The statement makes no claim
of rationality of $s$ or $x$ over $F$.

This is an intermediate comparison for Mœglin and Waldspurger, volume 1,
I.3.3, p. 60, following (1). To compare matching classes under Levi
inclusion one needs to relate the source tori of the two norm diagrams.
The cocharacter map comes from the common torus of the pair in I.3.1
by transporting both pinnings.
