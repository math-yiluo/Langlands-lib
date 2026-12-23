# The original parabolic on the fixed torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
p. 142, uses the groups $G_\eta$ and $M_\eta$ with hyperspecial
subgroups obtained by intersection. In §5.2, p. 148, the parabolic
coming from $P_0$ has the indicated Levi after passage to the
connected centralizer. `DiagramOriginalDirection` expresses both
facts on the torus of the unramified diagram before transport to
the barred group.

Here `D.G` denotes the original Levi $M$ inside $G$. The input
`P` is an ambient centralizer point. `exists_direction` assumes
that its adjoint action on $M$ agrees with the one in the diagram
and that the two integral models of $M$ agree. It constructs the
map $i:M_\eta\to G_\eta$ and a rational cocharacter $x$ of the
diagram's neutral fixed torus. Its image in $G$ defines the given
parabolic and has centralizer $M$. In $G_\eta$ its parabolic is the
inverse image of the given parabolic and its centralizer is represented
by $i$, with range equal to the inverse image of $M$. The two
`IsIntersectedModel` fields retain the diagram's model on $M_\eta$
and give intersections on rational and unramified integral points.

The proof applies `diagramCentralizerModels` with the prescribed
model and `diagramCentralizerFace` with the resulting auxiliary
torus. To put the resulting cocharacter on the diagram's torus,
`factor` first lifts it into its own centralizer. There it is central,
so it factors through every maximal torus by the maximal torus
centralizer theorem. Taking the torus of the diagram preserves the
cocharacter in $G_\eta$ and hence all the subgroup equalities.
Finally `central` uses the two commuting inclusion squares and the
centralizer equality in $G$ to show that the direction in the
diagram's original torus is central in $M$.
