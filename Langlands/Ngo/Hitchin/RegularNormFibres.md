# Connected fibres of the fixed group and the norm kernel

`Langlands.Ngo.Hitchin.RegularNormFibresStatement` concerns a proper surjection
$p:Z\to Y$ and a smooth commutative group scheme $J$ representing the units
of $Z$ over $Y$. A finite group $G$ acts on the cover over $Y$. On an open
$O$ the cover is étale and the action is simply transitive on each geometric
fibre. No assumption on the characteristic or the order of $G$ is needed.

Let $N$ be a free abelian group with a finite basis indexed by $I$, and let
$\rho$ be a representation of $G$ on $N$. The chosen power coordinates
identify $K$ with $J^I$ and $W$ with $K^G$. The action on $K$ combines the
deck transformations on units with the matrices of $\rho$. The group of
fixed points $F$ is the kernel of the map to $W$ with coordinates
$g-1$. The sum of translates defines the norm $K\to F$.
For every $y\in O$ the statement asserts connectedness of the two scheme
fibres over $\kappa(y)$, one of $F$ and the other of the kernel of this norm.

This is a derived step in the marked component calculation for Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
(printed pp. 72–73) and Proposition 5.5.1 (p. 98). For the marked component
of the normalized split cameral cover one uses the stabilizer action on the
component, the cocharacter lattice and the regular open. The two conclusions
are the fibre hypotheses in `SplitComponent.exists_of_neutralNorm`. Over
a geometric point of the regular open a chosen sheet permits extension of
units by one on the other sheets, which gives a section of the norm. This
explains why the connectedness assertions are specific to the regular open.
