# The self-Jacquet module for the covered equal-block Levi

Let `F` be a nonarchimedean local field, `r > 0`, and let `σ` be a central
two-cocycle on `GL_{2r}(F)` with values in the `n`-th roots of unity, where
`n` is invertible in `F`, with local splitting data `D`. Write `L̃` for the
full preimage in the cover of the block-diagonal Levi `GL_r × GL_r`
(`leviPreimage (twoBlocks r r hr hr) σ`) and `w̃ = kpSignedBlockWeyl σ hn hr`
for the lift of the signed block swap.

## Definition

`kpEqualBlockWeylConjugate σ D hn hr` is the endofunctor of smooth complex
representations of `L̃` given by conjugation by `w̃`. The element `w̃`
normalizes `L̃` (`kpSignedBlockWeyl_mem_normalizer`), so this is
`conjugationFunctor` at `w̃`.

## Theorem

`kpEqualBlockCuspidalJacquet_length_and_subquotient` takes the covered
cuspidal geometric lemma `KPLeviCuspidalGeometricLemmaStatement` as a
hypothesis (the Library proves it as `kpLeviCuspidalGeometricLemma`). For an
irreducible smooth representation `A` of `L̃` that is quasicuspidal on the
Levi (`IsKPLeviQuasicuspidal σ D hn (twoBlocks r r hr hr)`), let `J` be the
normalized Jacquet module, along the standard parabolic of the block shape,
of the normalized induction of `A`. Then `J` has length at most two, and the
Weyl conjugate `(kpEqualBlockWeylConjugate σ D hn hr).obj A` is a
subquotient of `J`.

This is the covered form of the familiar computation of the Jacquet module of
a product of two cuspidal representations. Kaplan, Lapid and Zou,
"Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field" (Represent. Theory
27, 2023), define the signed lift of the block swap in §6.3, p. 1076, and
give there the general formula for its conjugation action, which involves
Hilbert-symbol factors; equation (6.8), p. 1077, gives the exact block
interchange on the covered determinant-power subgroup. The conjugation
functor used here is the actual normalizer conjugation on the whole covered
equal-block Levi.
This file proves the statement above from the covered geometric lemma and
does not claim that the paper states it.

## Proof

The equal-block shape is the root shape of the root subset
`BlockShape.leviRootSubsetEquiv (2r) (twoBlocks r r hr hr)`. The proof works
in the whole-cover standard Levi family for that subset `I`, where the
geometric lemma applies to `I`, `I` and the full root set. A shape-equality
lemma, proved by substitution, moves both conclusions back to `L̃`, and
`isKPStandardCuspidal_of_isKPLeviQuasicuspidal` converts the cuspidality
hypothesis.

Length. The geometric lemma gives a filtration of the Jacquet composite.
A grade that is not full would need a proper subset of `I` with the same
cardinality as `I`, which is impossible, so such a grade is zero. Each full
grade is a conjugate of `A` and hence irreducible. The full grades come from
Weyl lifts that are pairwise in different covered Levi cosets. Each of these
lifts is a lift of a permutation matrix that normalizes `L̃`, so it lies in
`L̃` or in `w̃ L̃` (`kpPermutationLift_mem_levi_or_signedWeyl_coset`), and
there are at most two full grades. Additivity of length along the
filtration gives length at most two.

Subquotient. A lift of the permutation block swap that normalizes `L̃` lies
in the coset `w̃ L̃`, because the signed swap differs from the permutation
swap by a block-scalar sign. The exhaustion clause of the geometric lemma
gives a full grade whose lift lies in the same coset. Conjugations by two
elements of one left coset of a subgroup give isomorphic transports: the
second is the first composed with the inner conjugation by their difference,
and the inner conjugation is isomorphic to the identity. Thus the
`w̃`-conjugate of `A` is isomorphic to a grade of the filtration, hence to a
subquotient.

Comparison. `kpWholeLeviInductionJacquetIso` identifies the composite in the
standard Levi family with the normalized Jacquet module of the normalized
induction in the ambient cover. Length is invariant under this isomorphism,
and subquotients transfer along it.
