# Isomorphism invariance in the factors of the metaplectic tensor product

`coveredLeviBlockPowerTensorIsoOfPowerRestrictions` takes isomorphisms of
the restricted genuine representations on all blocks. It takes the
external tensor of the corresponding equivalences. Surjectivity of the
central product projection shows equivariance for the descended tensor
on the determinant-power Levi. `coveredLeviBlockPowerTensorIso` first
restricts the supplied block isomorphisms and then uses this construction.

`IsGenuineMetaplecticTensorProduct.of_powerRestriction_isos` composes the
witnessing map with the inverse of this tensor isomorphism. It witnesses
nonvanishing on the image of the original witness vector. Irreducibility
and the ambient central character refer to the same Levi representation.
`IsGenuineMetaplecticTensorProduct.of_block_isos` applies this result to
the restrictions of isomorphic block factors.

A weak equivalence of block representations is an isomorphism after a
determinant character twist by \(\chi\) with \(\chi^e=1\). On a block whose
determinant is an \(e\)-th power, the character is trivial. The actions of
the original and twisted block representations are equal after
restriction, so the restricted weak-equivalence isomorphism identifies
their determinant-power representations.
`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences` uses these
isomorphisms on every block to preserve the predicate for the same
Levi representation and ambient central character.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087.
See Definition 4.2 and Remark 4.4, pp. 1063–1064 (PDF pp. 23–24),
for weak equivalence and §4.2, (4.8), p. 1066 (PDF p. 26),
for the metaplectic tensor product. The retained source is
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
