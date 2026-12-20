# Packet pairings from the commutant of tempered induction

Arthur, *The Endoscopic Classification of Representations*, §6.6, pp. 354–355, uses equality of the parameter and representation theoretic R-groups to deduce bijectivity for induced tempered packets. Compare Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §7.6, pp. 212–213. This module isolates the linear algebra of the deduction on an existing packet. It uses normalized self-intertwiners and their action on the summands, without choosing an additive section of the component quotient.

Fix an inducing occurrence with character $\xi$ on $B$. Write $q:B\to C$ for the map of component groups and $p:C\to R$ for the map to the indexing group of self-intertwiners. `InducedRows` uses a complex vector space $V$ for the induced representation. Its nonzero subspaces $V_j$ indexed by the indicated ambient constituents span $V$. The operators $U_r$ are linearly independent. The action $A_c=d(c)U_{p(c)}$ is assumed to have scalar $\langle c,j\rangle$ on $V_j$, with $d(qb)=\xi(b)$. The span of the $A_c$ contains projections onto the individual $V_j$. For the kernel calculation only $\ker p\subseteq\operatorname{im}q$ is needed.

`InducedRows.common` proves by induction on linear combinations that two summands having the same character have the same scalar action of every operator in this span. A projection fixing one of the summands and killing the other distinguishes them, which proves `injective`.

Given a character $\chi$ of $C$ restricting to $\xi$, form

$$\sum_{c\in C}\chi(-c)A_c.$$

`fourier_ne` groups this sum according to $p(c)$. Each term over zero has coefficient one since $c=qb$ there. Thus the coefficient of $U_0$ is the nonzero integer $|\ker p|$. Linear independence implies that the operator is nonzero. If the character were absent, character orthogonality would make the operator zero on every summand, hence on their span. This proves `realizes`, including uniqueness.

`pairing_of_induction` takes the ambient packet to be multiplicity free on representation labels. By the branching identity and the Levi bijection, all occurrences with a fixed character belong to the induction selected by its restriction. Applying `realizes` there gives exactly one occurrence. `table_pairing_of_induction` uses two entries in the same local table. The branching identity, label multiplicity freeness and operator hypotheses remain inputs, including the harmonic analysis that identifies the R-group and proves the commutant description.
