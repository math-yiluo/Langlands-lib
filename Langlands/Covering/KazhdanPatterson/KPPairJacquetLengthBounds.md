# Jacquet length bounds from embeddings in two-factor products

`kpPairFactorJacquetLength` multiplies the normalized Jacquet lengths of two
representations along the two shapes of a refinement of their ordered
two-block Levi. `kpJacquetLength_oneBlock` identifies the one-block Jacquet
length with the original representation length.

Fix a locally split covered family, a faithful coefficient character,
and `KPMetaplecticTensorJacquetLengthFor` for that family. An irreducible
representation embedded in a product of two irreducible factors gives an
irreducible quotient of its Jacquet module on the ordered two-block Levi by
Frobenius reciprocity. For a refinement of that Levi, the tensor length
formula computes the length of the further Jacquet module of the quotient
as `kpPairFactorJacquetLength`. This gives the lower bound
`IsSubrepresentationOfKPPairProduct.kpPairFactorJacquetLength_le`.

Two embeddings give the sum bound
`IsSubrepresentationOfKPPairProduct.add_kpPairFactorJacquetLength_le`
when the products have the same ordered block sizes and ambient central
character and their first factors have distinct scalar power values at a
common scalar \(a \in F^\times\). All inducing factors and the common
subrepresentation are irreducible. The proof expresses both inducing tensors
with one comparison cochain. On the first factor, the
power of a scalar lift differs from the section lift of that scalar power by
a coefficient, which acts by the same nonzero scalar on both genuine
representations. The resulting distinct eigenvalues therefore separate the two
quotients of the coarse Jacquet module. Exactness for the further Jacquet
functor retains the sum of their lengths as a lower bound.

This is the length estimate for the two embeddings in Lapid–Mínguez,
*On parabolic induction on inner forms of the general linear group over a
non-archimedean local field*, Appendix A, Lemma A.9, equations (A.4) and (A.5).
The relative Jacquet length premise comes from Kaplan–Lapid–Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Proposition 5.1,
p. 1068. The quotient argument uses Frobenius reciprocity in Proposition
5.2(6), p. 1069.
