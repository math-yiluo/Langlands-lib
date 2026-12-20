# Connected classes in the residual packet

`Langlands.Endoscopy.Tempered.ResidualClassesStatement` is a consequence
of the restriction and sign conventions of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv 2410.13504v3, Remark 1.6.2, pp. 22–23.
It isolates the residual indexing needed in §D.2, pp. 181–182.

Take a positive-degree row with signs, a multiplicity-free full packet,
and `ResidualComponent B x s ε`. This last hypothesis includes, for even
orthogonal groups, the determinant action on the full packet and the
choice of representative prescribed by the component of \(s\).
The restriction of each occurrence to the identity subgroup is admissible
and has a finite splitting into irreducible admissible summands.

For any such splittings one can enumerate the distinct connected
isomorphism classes by \(\mathrm{Fin}(n)\) and choose an admissible
irreducible model for each. Each summand has a tag giving its class,
and every tag occurs. For a connected component parameter \(z\) the
sign of a full occurrence at \(z\) depends only on the tag of any
summand of its restriction. Here \(z\) must belong to the determinant
kernel in the even orthogonal case. The original indices of all
summands remain available for counting, including repetitions across
different full occurrences.

For every automorphism \(\theta\) of the identity subgroup acting by
conjugation by \(\epsilon\), each chosen model \(\rho\) admits an
equivalence \(\rho\simeq\rho\circ\theta\). The reason is naturality
of the paired action with respect to connected intertwiners, in
particular the projection onto a summand followed by its inclusion.
At a connected \(z\) the same naturality, now for the identity group
element, compares the two signs across any equivalent summands.
These conclusions concern individual classes, without an assertion
that their labels are distinct or that the outer action is fixed for
arbitrary parameters lacking the specified component.
