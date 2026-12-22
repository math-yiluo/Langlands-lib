# A pinned action from a signed triangular diagonal

`QuadraticRootBasisStatement` is a linear algebra construction for the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean application is separate. The construction relates the diagonal of a weight block to the diagram contribution to its determinant.

Fix an absolute coroot fibre `ClassicalPinned.lines L β` and a continuous character $\eta$ of a topological group $G$ with $\eta^2=1$. The predicate `ArtinBlocks.DiagramSigns` requires an involution on the fibre inducing the given diagram action. A Boolean marking selects one label in each two-element orbit. It also selects every fixed label in the odd unitary case and no other fixed labels.

Suppose that at $w\in G$ an operator $A$ on a finite-dimensional complex vector space has an upper triangular matrix whose diagonal entries, indexed bijectively by the fibre, are

$$t(\alpha)\,\eta(w)^{m(\alpha)}.$$

Here $t$ is a torus evaluation and $m$ is the marking interpreted as zero or one. `ArtinBlocks.DiagonalOn` records the triangular basis and the indexing without fixing an order on the fibre.

There is a continuous finite-dimensional representation $R$ of $G$ with `ClassicalPinned.RootBasis` for the specified diagram and character. After a linear identification, $A$ is a product $M R(w)$, where $M$ has triangular weights $t(\alpha)$ on the same fibre, as required by `LiftScalar.LeviPart`. This is an existence statement at the chosen element. It does not require the two factors to commute.
