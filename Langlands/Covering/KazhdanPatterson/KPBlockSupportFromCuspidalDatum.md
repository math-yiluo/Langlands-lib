# Weak block support from a standard cuspidal datum

Work over a nonarchimedean local field with a locally split family of
central \(\mu_n\)-covers, \(n\) invertible in the field, and a fixed
faithful coefficient character. The hypothesis `hmd` identifies the
block cocycle with the pullback of the ambient cocycle using a comparison
with cochain one on every positive-rank block shape. The published
parameter-\(c\) family has this property by Kaplan, Lapid, and Zou,
Lemma 4.1(2), equation (4.3a), p. 1062, as supplied by
`kpHilbertFamily_blockComparison`.

`exists_isKPWeakBlockSupport_of_rootEmbedding` starts with a genuine
metaplectic tensor of irreducible factors on a nonempty coarse standard
Levi, embedded in normalized relative induction of an irreducible
cuspidal datum on a finer standard Levi. The fine datum has a
metaplectic tensor realization whose factor classes within each coarse
block give the weak support of that block's factor, as recorded by
`IsKPWeakBlockSupport`. The conclusion retains the fine tensor for
transport under permutations.

The proof transports from root subsets to block refinements and uses
adjunction to see that the finer representation is genuine. The refined
induction factor theorem uses the comparisons on the coarse, inner, and
flattened shapes to give the fine tensor and the coarse weak supports.
Reindexing each refined block identifies the support with the multiset
filtered by its coarse label.

The calculation uses the weak cuspidal support of Kaplan, Lapid, and Zou,
*Classification of irreducible representations of metaplectic covers of
the general linear group*, §5.4. It supplies block supports for comparing
the grades of Proposition 5.7 in §5.5, p. 1071, in the irreducibility
argument of the proof of Theorem 7.5, p. 1084.
