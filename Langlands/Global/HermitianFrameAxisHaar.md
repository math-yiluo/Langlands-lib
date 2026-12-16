# Haar preservation of the frame norm correction

`IsFrameFiltrationAt σ a c e I J` adds the relation $J_0=eI\subseteq I$
to `IsDeepFrameFiltration`, with $e$ an idempotent scalar. The three
conditions are that $J_0$ lies in $I$, multiplication by $e$ carries $I$
into $J_0$ and acts identically on $J_0$.

For a continuous involution on a Hausdorff second countable topological
ring with continuous multiplication by each scalar, `changeOfVariables`
shows that the coordinate change $x\mapsto x+f(x)$ given by
`FrameAxis.correction` permutes $I^3$ and preserves additive Haar measure
restricted to it, assuming $I$ compact and the Borel measurable structure.
The assertion applies to both choices of axis.

The proof uses `IsFiltrationPerturbation` for the product filtration
$J_n^3$, which inherits compactness, descent and separation coordinate by
coordinate. Write $P$ for the frame pairing with inverse line coefficient.
The ordinary and weighted half product bounds place $cP(u,v)$ in
$J_{n+m+1}$ for $u\in J_n^3$ and $v\in J_m^3$. In particular the inserted
correction lies in $J_1$. If $x-y\in J_n^3$, then $ex-ey=x-y$ and

$$cP(ex,ex)-cP(ey,ey)=cP(x-y,ex)+cP(ey,x-y)\in J_{n+1}.$$

Inserting in the appropriate coordinate preserves this gain. The result
then follows from the bijection and measure theorems of `CompactFiltrationHaar`.
