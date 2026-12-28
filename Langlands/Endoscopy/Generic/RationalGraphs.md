# Rational conjugacy between two fixed Cartans

Let $F$ be a nonarchimedean local field of characteristic zero. For a
group scheme $G$ and kernel $P$ satisfying `P.IsKernel`, take regular
Lie algebra points $x,y$. Equip their Cartans with the self-dual
measures `P.dZ x` and `P.dZ y`.

`RationalGraphsStatement` gives a list without repetitions of at most
`weylOrder G y` linear isomorphisms from the Cartan of $x$ to that of
$y$. Each preserves the indicated measures and acts on the entire
source Cartan by conjugation by a single element of $G(F)$.
For $v,w$ in the respective Cartans, regular in the ambient Lie algebra,
$w$ is rationally conjugate to $v$ if and only if exactly one listed map
sends $v$ to $w$.

This is a consequence of the rational Weyl fibre count and centralizer
measure transport. It permits the rational conjugations in the ordinary
Lie algebra comparison for AGIKMS, Appendix D.3, pp. 183–185, to be
handled by finitely many changes of variables.
