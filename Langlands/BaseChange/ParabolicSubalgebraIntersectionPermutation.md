# Adjoint orbits meeting permuted standard parabolic subalgebras

## Statement

Let \(K\) be a field, \(n\) a natural number and \(B\) a block shape of
\(n\) (`BlockShape n`: positive block sizes \(B_1, \dots, B_t\) with sum
\(n\)). `parabolicSubalgebra K B` is the set of matrices
\(Y \in M_n(K)\) with \(Y_{xy} = 0\) whenever the block of the coordinate
\(y\) comes before the block of \(x\) (`BlockShape.coordinateBlock`). These
are the block upper triangular matrices: the Lie algebra
\(\mathfrak p(B, K)\) of the standard parabolic subgroup `B.parabolic K`.

`ParabolicSubalgebraIntersectionPermutationStatement` says: let \(K\) be
finite and let \(B\), \(C\) be block shapes of \(n\) whose lists of block
sizes are permutations of each other. Then for every \(X \in M_n(K)\),
\[
  \#\{Y \in \mathfrak p(B, K) : Y = g X g^{-1} \text{ for some }
    g \in GL_n(K)\}
  = \#\{Y \in \mathfrak p(C, K) : Y = g X g^{-1} \text{ for some }
    g \in GL_n(K)\}.
\]
In words, every orbit \(\gamma\) of \(GL_n(K)\) acting on \(M_n(K)\) by
conjugation satisfies
\(|\gamma \cap \mathfrak p(B, K)| = |\gamma \cap \mathfrak p(C, K)|\).
The theorem `parabolicSubalgebraIntersectionPermutation` proves it.

### Relation to the source

In the proof of Lemme V 8, Waldspurger replaces the group equality (1) of
V 7, \(|\gamma \cap P(\alpha, \mathbb F_q)| =
|\gamma \cap P(\beta, \mathbb F_q)|\), by the equality
\(|\gamma \cap \mathfrak p(\alpha, \mathbb F_q)| =
|\gamma \cap \mathfrak p(\beta, \mathbb F_q)|\) for adjoint orbits
\(\gamma\), and says it is easily proved. Here \(\beta\) is a cyclic
rotation of the partition \(\alpha\). The printed text puts these
subalgebras in \(M(n/e, \mathbb F_q)\). In V 8 the partition \(\alpha\)
is a partition of \(n\) and no \(e\) occurs, so the subalgebras are those of
\(M(n, \mathbb F_q)\), as stated here. The statement here allows any
reordering of the block sizes, not only a cyclic one. The group equality is
`parabolicIntersectionPermutation`.

## Proof

Write \(F_0\) for the standard flag of type \(B\)
(`standardParabolicFlag K B`) and let \(GL_n(K)\) act on the flags of type
\(B\) (`ParabolicFlag K B`). Say that a matrix \(Y\) *stabilizes* a flag
\(F\) when it maps every step of \(F\) into itself (`Stabilizes`).

**Stabilized flags.** A matrix \(Y\) stabilizes \(F_0\) exactly when
\(Y \in \mathfrak p(B, K)\) (`stabilizes_standard_iff`). One direction
applies \(Y\) to the coordinate vector of \(y\), which lies in the step
just after the block of \(y\). The other computes \(Y v\) entry by entry.
The flags of type \(B\) stabilized by \(Y\) are the flags of
\(Y\)-invariant subspaces from \(0\) to \(K^n\) whose dimension increments
are the block sizes \(B_1, \dots, B_t\) in order
(`stabilizedFlagEquiv`, built from `flagFamilyEquiv`). By
`invariantFlagPermutation`, the number of such flags does not change when
the increments are permuted. So \(Y\) stabilizes as many flags of type
\(B\) as of type \(C\) (`card_stabilized_perm`).

**Double counting.** Fix \(X \in M_n(K)\) and count the
\(g \in GL_n(K)\) such that \(X\) stabilizes \(g F_0\)
(`card_stabilized_mul_card_parabolic`).

- By the flag \(g F_0\): the group acts transitively on flags of type
  \(B\), and the stabilizer of \(F_0\) is `B.parabolic K`
  (`parabolicFlagGeometry`). So the count is the number of flags stabilized
  by \(X\) times \(|P(B, K)|\).
- By the conjugate \(g^{-1} X g\): \(X\) stabilizes \(g F_0\) exactly
  when \(g^{-1} X g\) stabilizes \(F_0\) (`stabilizes_smul_iff`), that is,
  when \(g^{-1} X g \in \mathfrak p(B, K)\). Each element \(Y = b X b^{-1}\)
  of the orbit is reached by the \(g\) with \(b^{-1} g^{-1}\) in the
  centralizer \(\{c : c X c^{-1} = X\}\). So the count is
  \(|\gamma \cap \mathfrak p(B, K)|\) times the order of the centralizer.

**Conclusion.** The same identity holds for \(C\). The numbers of
stabilized flags agree, and \(|P(B, K)| = |P(C, K)|\) by
`parabolicIntersectionPermutation`. The centralizer contains \(1\), so its
order is positive and can be cancelled. This gives
\(|\gamma \cap \mathfrak p(B, K)| = |\gamma \cap \mathfrak p(C, K)|\).

The source gives no proof of the equality. The argument here is the one
`parabolicIntersectionPermutation` uses for the group equality, with the
action of a matrix on flags in place of the action of a group element.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991), 852–896:
Lemme V 8 and its proof (printed p. 873), with the equality (1) in the
proof of Lemme V 7 (printed p. 873).
