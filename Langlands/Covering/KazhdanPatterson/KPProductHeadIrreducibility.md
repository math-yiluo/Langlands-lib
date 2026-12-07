# Irreducibility from diagonal Jacquet support matrices

`KPHasDiagonalSupportMatrices` means that every Jacquet support matrix of the inducing
family has zero entries off its diagonal.

For a family of covers and irreducible genuine representations of the blocks of \(B\),
`IsKPSupportMatrix.eq_zero_of_head_avoidance` gives a sufficient condition for all
support matrices of the family to be diagonal. Assume that for each block \(i\) a weak
cuspidal class \(v_i\) occurs in every nonzero Jacquet head of its representation
(`KPJacquetHeadContains`) and is absent from every weak cuspidal support of every earlier
block. A nonzero entry in row \(i\), column \(j<i\), would produce a nonempty head of row
\(i\), ending at column \(j\). The head would contain \(v_i\), so some column up to
\(j\) would also contain \(v_i\). Hence the matrix is upper triangular. The row and
column sums with matching indices are equal by uniqueness of weak cuspidal support.
Applying `jacquetSupportChunks_eq_diagonal` to the transpose gives diagonality.

`KPProductIrreducibilityCriterionFor.of_diagonal` applies Corollary 5.5 of Kaplan,
Lapid and Zou to a nonzero finite-length genuine representation that embeds in a product
and is a quotient of the reversed product at the same central character. `IsKPInducedProduct`
supplies the two metaplectic tensor products and their induction isomorphisms. The support
criterion gives the required Jacquet multiplicity one for the forward inducing tensor
product. These two criteria are explicit hypotheses for the given family of covers.
`IsKPInducedProduct.isIrreducible_of_reverse_of_diagonal` specializes this to a product
which is also a realization of its reversed product. The identity maps give the
subrepresentation and quotient, and normalized induction from the irreducible tensor
product gives finite length and nonvanishing in positive rank.

The head condition is the earlier-column form of the support argument of Lemma 5.8.
For a family of segments, it can be applied using a cuspidal endpoint and the Jacquet
formulas of Proposition 7.2. The combination of reversal and Jacquet multiplicity
one is the irreducibility step in Mínguez–Sécherre, Corollaire 7.32.

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local field*,
  Represent. Theory 27 (2023), pp. 1070–1071 (Corollary 5.5, Proposition 5.7 and
  Lemma 5.8), and p. 1082 (Proposition 7.2). [DOI](https://doi.org/10.1090/ert/659)
- A. Mínguez and V. Sécherre, *Représentations lisses modulo ℓ de GLₘ(D)*,
  Duke Math. J. 163 (2014), §7.3.5, pp. 855–856 (Corollaire 7.32).
