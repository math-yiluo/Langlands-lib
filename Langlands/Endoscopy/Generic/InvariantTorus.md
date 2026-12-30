# The torus for the relative invariant

`Langlands.Endoscopy.Generic.InvariantTorusStatement` concerns two maximal
tori $i:T\to G$ and $j:T'\to G$ of a semisimple group over a field $F$.
For each algebraically closed extension $K/F$, there is a torus $U$ over
$F$ and there are $F$-maps $l:T\to U$ and $r:T'\to U$ satisfying
`TransferFactor.IsInvariantQuotient`.
The product $l(x)r(y)$ runs through $U(K)$ and equals $1$ precisely when
$i(x)=z^{-1}$ and $j(y)=z$ for some $z\in Z(G(K))$.

This is an auxiliary construction for the relative transfer factor used in
the comparison of regular orbits in AGIKMS, Appendix D.3, pp. 184–185.
It supplies the geometric point presentation required for the relative
invariant when the ambient group is the simply connected cover of the
derived group. Only semisimplicity of the ambient group is needed here.
