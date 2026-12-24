# Which identity subgroups need the binary test?

Write $F$ for a $p$-adic field. The even orthogonal matrix model `points m d` is the special orthogonal group of $m$ hyperbolic planes and the binary plane with diagonal form $\langle 2,-2d\rangle$. The first part of `OrthogonalTestsStatement` says that this group is abelian exactly when $m=0$. When $d$ has no square root in $F$, the group for $m=0$ is compact. The compactness assertion includes residue characteristic two.

At an arbitrary packet key, `OrthogonalIdentity` asks for a topological group identification of the specified identity subgroup with this model in positive even orthogonal dimension $2(m+1)$. The square class is required to be trivial exactly for the split index. At the even orthogonal index of degree zero the full group is required to be trivial. Other families require no additional identification.

Under that hypothesis the identity subgroup is abelian of index two exactly when `G.Binary` holds, meaning an even orthogonal index of standard degree two. At such an index different from the split binary index, this subgroup is compact as a subset of the full group. Consequently [the local tests](PadicLate.md) follow from two inputs alone once the groups are identified.

* Outside the binary indices, require the tempered coefficient condition modulo the full center on every packet member.
* At the split binary index, require [the specified principal transfer](BinaryTransfer.md) for some reciprocity data.

This assertion about the tests holds at an arbitrary parameter for which those inputs are provided. ECR1 and temperedness of the parameter enter when applying `PadicLateStatement`. The result neither constructs the identification of an abstract local system nor proves the split character identity.

This criterion is derived from the matrix model and the component counts on [the local table](LocalPackets.md). The binary distinction is the one used by Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Example 4.4.1, p. 89. See also their §1.6, pp. 21–22, for the use of the full even orthogonal group and its identity component.
