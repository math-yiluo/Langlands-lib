# Geometric comparison of the tori of two twisted centralizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, uses the restriction of conjugation by $y$ from
$M_\eta$ to $M_{y\eta y^{-1}}$. The inverse of this restriction occurs
in $\bar\psi[y]$. Adjusting $y$ on the right by $M_\eta$ leaves the
twisted point unchanged. `DiagramTorusConjugacyStatement` isolates the
geometric assertion needed to align the tori by such an adjustment.

Let $K$ be an algebraic closure of a field $F$ of characteristic zero.
Let $h:D\hookrightarrow M$ and $f:H\hookrightarrow M$ be closed
subgroup embeddings into an affine group scheme. Assume $D$ connected
reductive and $H$ equipped with the pinning data `n`. Write $N=h(D(K))$.
If $y\in M(K)$ carries $N$ onto $f(H(K))$ by conjugation, there is a
unique isomorphism $q:D_K\to H_K$ satisfying
$$
f_K\circ q=\operatorname{Int}(y)\circ h_K .
$$

For any maximal torus embedding $j:T_{\bar G}\to D_K$ from the split
pinning torus of `g`, the assertion also gives a change of cocharacters
$e$ satisfying `IsDiagramTorusTransport` for $h_K\circ j$. Thus $e$
comes from an actual torus isomorphism $d:T_{\bar G}\to T_H$. With
$i_H$ the split pinning inclusion there is an $a\in N$ such that
$$
f_K\circ i_H\circ d=\operatorname{Int}(ya)\circ h_K\circ j .
$$
The assertion concerns geometric tori. It imposes no uniqueness on
$e$ and makes no claim that the chosen torus isomorphism descends to
$F$ or respects a Borel subgroup.
