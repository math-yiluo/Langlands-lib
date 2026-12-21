# Selecting the smaller residual class before the summand

For [the transfer statement](GoodPartHNT.md), apply `InductionSquare.lift` from [the induction square argument](GoodPartSquareProof.md) to the coefficient at the original tempered residual occurrence $d$. This selects $c=L(i)$ with nonzero vertical coefficient at $d$. The tempered subset condition gives injectivity of the ambient label. Thus `branching_source` from [the tempered branching calculation](GoodPartAubertProof.md) gives coefficient one and equality of the two characters along the component map. Evaluate at the matching generators.

Apply the smaller `tadic` existence criterion with this particular $c$. The `ag` criterion and positivity of the doubled segments give the standard module of the selected summand $s$. Its lift has the larger standard data since
$$
(m+\operatorname{doubled}(\rho,a,b))+P=(m+P)+\operatorname{doubled}(\rho,a,b).
$$
Evaluate the full class identity at $A(s)$. The left coefficient contains the term indexed by $s$, so a larger summand $r$ has this label. The larger `sub` criterion puts both $r$ and the original mark in the same opposite standard induction. The uniqueness part of `tadic` identifies the two indices. This step keeps the prescribed residual term even in the two-summand case.

Apply ambient pairing compatibility and restrict by `SamePairing.restrict` from [the component comparison](GoodPartProof.md). The smaller realization supplies a projection left inverse to the inclusion, proving injectivity as well.
