# Separating the two central unipotent translates in split $SL_2$

`Langlands.Stabilization.Geometric.sl2TraceProjection` proves
[`SL2TraceProjectionStatement`](SL2TraceProjection.md) for every normed
field $F$ of characteristic zero with ultrametric distance. Write
$G=SL_2(F)$. The proof uses only the topology of $G$ and the matrix
trace, with no local compactness assumption on $F$.

## The projector and its action on a trace fibre

The trace is continuous on $G$ because it is the sum of the two diagonal
entries. The ultrametric open ball of centre $2$ and radius $\lVert4\rVert$
is clopen, so its inverse image
$$
V=\{x\in G : \lVert\operatorname{tr}(x)-2\rVert<\lVert4\rVert\}
$$
is clopen. The linear map `SchwartzBruhat.cutoff` from
[`SchwartzBruhatBoxDecomposition`](../../HarmonicAnalysis/SchwartzBruhatBoxDecomposition.md)
gives $Pf=\mathbf{1}_V f$. This is again locally constant and compactly
supported. Since every nonzero value of $Pf$ occurs in $V$,
`SchwartzBruhat.cutoff_eq_self` gives $P(Pf)=Pf$.

Let $T$ be supported on the fibre $\operatorname{tr}^{-1}(t)$ in the sense
of [`Distribution.supportedOn`](../../HarmonicAnalysis/Distribution/Subspace.md).
If $\lVert t-2\rVert<\lVert4\rVert$, then $Pf-f$ vanishes on the fibre,
so $T(Pf-f)=0$. Otherwise $Pf$ vanishes there and $T(Pf)=0$. Thus
$T\circ P$ equals $T$ in the first case and zero in the second.

## The central translates and restricted tests

By `Matrix.isNilpotent_trace_of_isNilpotent` the trace of a nilpotent
matrix is nilpotent, hence zero in $F$. Applying this to $x-I$ and $x+I$
places the two central unipotent translates in the fibres at $2$ and $-2$,
respectively. `Distribution.supportedOn_mono` transfers support to these
fibres. Characteristic zero gives $\lVert4\rVert>0$, so $2$ is inside the
ball. The distance from $-2$ to $2$ is $\lVert-4\rVert=\lVert4\rVert$,
so the strict inequality excludes $-2$. Consequently $D\circ P=D$ for a
distribution on the first translate and $E\circ P=0$ for one on the second.

Suppose $\operatorname{tsupp}(f)\subseteq U$ and $T(f)=0$ for all $T\in B$,
where each $T$ is supported on a single trace fibre. The nonzero set of
$Pf$ is the intersection of $V$ with the nonzero set of $f$. Taking closures
shows that $\operatorname{tsupp}(Pf)\subseteq U$. Also $T(Pf)$ is either
$T(f)$ or zero by the fibre calculation, so $Pf$ satisfies all the same
restrictions. If $D+E$ vanishes on the restricted tests, then
$$
0=D(Pf)+E(Pf)=D(f).
$$
Applying the vanishing hypothesis to $f$ now gives $E(f)=0$ as well.
