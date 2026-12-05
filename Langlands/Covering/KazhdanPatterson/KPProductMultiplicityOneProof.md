# Multiplicity one for products of genuine representations

`kpProductMultiplicityOne` proves `KPProductMultiplicityOneStatement`, the multiplicity-one
assertions of Kaplan, Lapid and Zou, Lemma 5.8 for Kazhdan–Patterson covers. The proof uses
two results.

* `kpJacquetInductionSupportCriterion` proves that if every support matrix of the factors
  is diagonal, then \(\tau\) has multiplicity one in
  \(r_B(i_B(\tau))\) and in \(r_B(\bar i_B(\tau))\).
* `kpInductionSocleCosocleOfJacquetMultiplicityOne` gives the unique irreducible subrepresentation
  of \(i_B(\tau)\) and the unique irreducible quotient of \(\bar i_B(\tau)\) from the respective
  Jacquet multiplicities. Each has Jordan–Hölder multiplicity one in its induced representation.

## Diagonal support matrices

The mathematical content of the file is `IsKPSupportMatrix.eq_zero_of_ne`. Under the tail
condition of Lemma 5.8 (the hypothesis of `KPProductMultiplicityOneStatement`, expressed with
`KPJacquetTailAvoids`), every support matrix \(P\) of \(\pi\) is diagonal. This is the
combinatorial step in the proofs of Mínguez, Proposition 2.1, and of Lemma 5.8.

1. Fix a row \(i\). The part \(\sum_{j>i}P_{ij}\) of row \(i\) in later columns lies in
   \(\sum_{j>i}\sum_l P_{lj}\). Each column sum \(\sum_l P_{lj}\) is a weak cuspidal support of
   \(\pi_j\).
2. Suppose \(\sum_{j>i}P_{ij}\ne 0\). If the earlier part \(\sum_{j\le i}P_{ij}\) is zero, the
   whole row, a weak cuspidal support of \(\pi_i\), lies in that sum. This contradicts the first
   clause of the tail condition. Otherwise both parts have positive total size, because every
   member of a weak cuspidal support has positive size (`IsKPWeakCuspidalSupport.fst_pos`).
   Their sizes add up to the size of block \(i\) (`IsKPWeakCuspidalSupport.sum_fst_eq`). The
   third clause of `IsKPSupportMatrix`, applied to the cut after column \(i\), gives an
   irreducible subquotient \((\sigma_1\otimes\sigma_2)_\omega\) of the Jacquet module of
   \(\pi_i\). The later part is a weak cuspidal support of \(\sigma_2\) and lies in the same sum.
   This contradicts the second clause of the tail condition.
3. So \(P_{ij}=0\) for \(i<j\). The matrix of total sizes is then lower triangular. Its \(i\)-th
   row sum and \(i\)-th column sum both equal the size of block \(i\). Such a matrix of natural
   numbers is diagonal. The private lemma `nat_matrix_eq_zero_of_lower` deduces this from
   `jacquetSupportChunks_eq_diagonal` (module `KPJacquetMultiplicityCombinatorics`), applied to
   multisets over `Unit`.
4. An off-diagonal entry has total size zero and members of positive size, so it is empty.

## The theorem

`kpProductMultiplicityOne_of_inputs` applies the support criterion with the diagonality of step 4.
This gives assertion 1 and the multiplicity one of \(\tau\) in \(r_B(\bar i_B(\tau))\). The two
parts of the socle and cosocle result give assertions 2 and 3. `kpProductMultiplicityOne` supplies
the two proofs from `KPJacquetInductionSupportCriterionProof` and `KPInductionSocleCosocleProof`.

## Sources

* E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023), §5.5, Lemma 5.8 and the sentence preceding it.
* A. Mínguez, *Sur l'irréductibilité d'une induite parabolique*, J. Reine Angew. Math. 629
  (2009), §2, Proposition 2.1, Corollaire 2.2 and Lemme 2.3.
