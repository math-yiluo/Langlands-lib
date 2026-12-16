# The positive weight support in Silberger’s cone decomposition

`Langlands.rootWeightConeDecomposition.{u, v}` proves
[`Langlands.RootWeightConeDecompositionStatement.{u, v}`](RootWeightConeStatement.md).
The index type and the real inner product space have independent universes.

## Proof

Write \(\alpha_i\) for `roots i` and \(\lambda_i\) for `weights i`.
The finite root basis supplies `FiniteDimensional ℝ E` by
`roots.finiteDimensional_of_finite`. Apply the basis corollary
`Langlands.Renard.coneProjectionStatements.{u, v}.2` to this basis, the
underlying family of the weight basis and the given pairings
\(\langle\alpha_i,\lambda_j\rangle=\delta_{ij}\). The first conjunct at
\(x\) gives a unique set \(R\) of root indices for which
\[
  x=\sum_{i\notin R}c_i\lambda_i-\sum_{i\in R}d_i\alpha_i,
  \qquad c_i>0\ (i\notin R),\quad d_i\geq 0\ (i\in R).
\]

Silberger’s set is \(F=R^c\). Since complement is a bijection on `Finset ι`,
`compl_bijective.existsUnique_iff` lets us prove unique existence of \(F\)
by proving unique existence of \(R\) with the target property at \(R^c\).
`Finset.compl_eq_univ_sdiff` and `compl_compl` turn the root index set
\(I\setminus R^c\) back into \(R\), giving precisely the corollary above.
The same coefficient functions work in both descriptions. Only the set is
unique, and unused values of the functions remain unrestricted.

The corollary applies to any basis and its inner-product dual, so the proof
retains Silberger’s hypothesis on pairings of distinct roots without using
it. When the index type is empty, the basis spans the zero space and
complement fixes the empty set. Both sums vanish.

## Sources and scope

- A. J. Silberger, *The Langlands quotient theorem for p-adic groups*,
  Math. Ann. **236** (1978), p. 103 (PDF p. 9), §7, paragraph preceding
  Lemma 7.1, the lemma and its proof. The statement takes the root span
  itself as the space, accounting for orthogonality to the split center.
  Silberger refers to Langlands, Lemma 4.4, p. 87. This proof uses Renard’s
  corollary independently of that preprint citation and its pagination.
  Source `provided-5423f8a28c0b7ad5a7f9a07a3d55d399d5162a798fecd70bf11a5d75fa8b9354`,
  SHA-256 `4f437d7ee21c65e43ede0a34b9a6b274cf4d947c23ad7637976bd38fd72fdac5`.
- David Renard, *Représentations des groupes réductifs p-adiques*,
  French edition of 9 July 2026, V.5.5, pp. 127–129 (PDF pp. 133–135),
  especially the Corollary on p. 128. The
  [Lean proof](../../Analysis/RenardConeProjectionProof.md) uses the projection
  inequality on the closed cone. It avoids the inaccurate strict-dual display
  preceding the Corollary. The restriction to proper cones in the
  [formal Proposition](../../Analysis/RenardConeProjectionStatements.md),
  part (iii), does not apply to the basis corollary.
  Source `renard-2026-representations-groupes-reductifs-padiques`,
  SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
