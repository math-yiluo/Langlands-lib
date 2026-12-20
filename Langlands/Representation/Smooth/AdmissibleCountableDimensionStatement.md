# Admissible representations have at most countable dimension

`Langlands.AdmissibleCountableDimensionStatement` states the following. Let $G$ be a
topological group that is Hausdorff, locally compact and totally disconnected, and whose
topology is first countable. Then every admissible complex representation $\rho$ of $G$ on a
space $V$ has $\dim_{\mathbb C} V \le \aleph_0$, that is `Module.rank ℂ V ≤ Cardinal.aleph0`.
The file states this result and does not prove it.

## Conventions

Admissibility is the Library's `Langlands.IsAdmissible` of
`Langlands.Representation.Smooth.Definitions`: $\rho$ is smooth (every vector is fixed by
an open subgroup) and for every open subgroup $K$ the fixed vectors
`Langlands.fixedVectors ρ K` form a finitely generated $\mathbb C$-module. The dimension is the
algebraic dimension `Module.rank`. The group hypotheses are typeclass binders of the
statement: `IsTopologicalGroup`, `T2Space`, `LocallyCompactSpace`,
`TotallyDisconnectedSpace` and `FirstCountableTopology`. The groups of rational points
of reductive groups over a non-archimedean local field satisfy them, being second
countable.

## Mathematical content

This is a standard fact about admissible representations of $p$-adic groups. By van
Dantzig's theorem the open subgroups of $G$ form a neighbourhood basis of the identity,
so first countability gives a sequence $K_1, K_2, \dots$ of open subgroups such that
every open subgroup contains some $K_n$. Every vector of $V$ is fixed by an open
subgroup, hence by some $K_n$, so $V = \bigcup_n V^{K_n}$ is a countable union of
finite-dimensional subspaces.

## Role

Countable dimension is the hypothesis of Schur's lemma in the form
`Langlands.countableDimensionalSchur` (`Langlands.Representation.Schur.CountableDimensionProof`):
an endomorphism of an irreducible complex representation of at most countable dimension
is a scalar. Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, work in §1.3
(printed p. 17) with the category of smooth admissible representations of finite
length. In the proof of Proposition B.3.2 they use that a self-intertwining operator of
an irreducible induced representation is a scalar, and in the proof of Corollary B.3.3
(printed p. 161) they cite Schur's lemma (both in Appendix B.3, printed pp. 159–161). This statement
supplies the countability that the Library's Schur lemma needs for admissible
representations, such as the normalized parabolic inductions
`Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators.ind` of a local packet
table, which are admissible by the field `PacketTable.Transfers.Operators.adm`.

For irreducible smooth representations the Library already proves countable dimension
without admissibility: `Langlands.Renard.Smooth.sigmaCompact_irreducible_rank_le_aleph0`
for σ-compact groups and `Langlands.Whittaker.MirabolicRigidity.rank_le_aleph0` for
separable groups. An admissible representation need not be irreducible or finitely
generated, so those results do not cover this statement.
