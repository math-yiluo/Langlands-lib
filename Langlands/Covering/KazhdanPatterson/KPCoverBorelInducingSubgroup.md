# The standard Borel inducing subgroup and its character

`KPCoverBorelInducingSubgroupStatement` identifies any inducing subgroup in
`IsCoverTorusInducingCharacter` at the standard Borel with
`kpRationalPowerCenterSubgroup D c σ`, assuming power-center centrality and
maximal abelianness of the rational power-center subgroup. The arithmetic
facts behind these assumptions are the torus commutator calculation and
Lemma II.1.1 of Kazhdan and Patterson, *Metaplectic forms*, p. 107.

The proof uses the standard Borel Levi preimage and rational Levi lift
comparisons to put the inducing subgroup \(H\) inside the covered diagonal
torus and the lifted rational diagonal inside \(H\). The power center
centralizes \(H\) in the covered torus, so maximality of \(H\) puts it in \(H\).
Thus \(H\) contains the rational power-center subgroup. Centralizer
antitonicity and maximality of that subgroup give equality.

Restricting the inducing character to the power center gives \(\omega\).
Its restriction along the coefficient inclusion gives \(\epsilon\), which
is injective by faithfulness on the covering kernel. Continuity and rational
triviality restrict to \(\omega\), giving `IsKPEisensteinCharacter`. The
original character, transported along the subgroup equality, satisfies
`IsKPRationalExtension` for \(\omega\).
