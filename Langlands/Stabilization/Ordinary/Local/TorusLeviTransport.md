# Transport of a parabolic and Levi by matching the torus

`TorusLeviTransportStatement` isolates the compatibility needed when comparing a Levi and torus over a larger field in Arthur, *A stable trace formula III*, §7, (7.4) and the proof of Lemma 7.2, pp. 98 and 100–101. It is a derived consequence of base change of dynamic subgroup functors and uniqueness of their representing objects.

Fix a commutative group scheme $T$ over $S$, a cocharacter $\nu$ of $T$, and a chain
$$T\xrightarrow{t} M\xrightarrow{m} P\xrightarrow{p} G$$
with composite $i$. Suppose that $p$ and $p\circ m$ represent the dynamic parabolic and the centralizer of $i\circ\nu$, as in `PresentsTorusLevi`. Then the pulled back chain with the base changed cocharacter satisfies the same conditions over every $S'\to S$.

Let $T\xrightarrow{s} N\xrightarrow{n} Q\xrightarrow{q} H$ be another such presentation for the same $\nu$, with composite $j$. For a fixed isomorphism $e:G\to H$, the equality $e\circ i=j$ holds exactly when there is a unique pair of isomorphisms $a:P\to Q$ and $c:M\to N$ satisfying
$$q\circ a=e\circ p,\qquad n\circ c=a\circ m,\qquad c\circ t=s.$$
`MatchesTorusLevi` is this conjunction of commuting squares. Uniqueness concerns the pair for fixed $e$. No maximality or reductivity assumptions are needed once the subgroup presentations are given.
