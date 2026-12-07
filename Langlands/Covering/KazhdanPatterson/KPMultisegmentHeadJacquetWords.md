# Cuspidal Jacquet words of a product of segment heads

Module `Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadJacquetWords`.

This module is the counterpart, for products of segment **heads** \(L(\Delta)\), of the module
`KPMultisegmentJacquetWords` (products of segment socles \(Z(\Delta)\)) and of the embedding
lemma of `KPMultisegmentWordRecognition`. The family of covers is that of
`KPMultisegmentProduct`: for each rank \(s\), the cover \(\widetilde{\mathrm{GL}}_s\) is given by
the cocycle `(K s).pointwiseMul (determinantTwist H c)` with values in the \(n\)-th roots of
unity, with local splitting `D s`, faithful coefficient character `ε` and
`hn : (n : F) ≠ 0`. A segment is a `KPCuspidalSegment`
\(\Delta = [\rho\nu_\rho^a, \rho\nu_\rho^b]\) with members \(\rho\nu_\rho^{a+i}\)
(`Δ.val.member i`), length \(\ell = b - a + 1\) (`Δ.val.length`) and cuspidal shape
`Δ.val.shape`. `KPSegment.reverse Δ` is the segment with the same members in decreasing order
(step \(-s\)), and `Δ.val.factorsDown` is the family
\(\rho\nu_\rho^b, \rho\nu_\rho^{b-1}, \dots, \rho\nu_\rho^a\) on `Δ.val.shape`. For an ordering
\(d\) (`KPMultisegmentOrdering`, segments \(\Delta_1, \dots, \Delta_k\)),
`d.IsCosocleProduct ω P` says that \(P\) is the normalized induction along `d.shape` of a
metaplectic tensor product, for the central character \(\omega\), of heads \(L(\Delta_i)\)
(`IsKPSegmentHead`), that is \(P \cong (L(\Delta_1) \times \cdots \times L(\Delta_k))_\omega\).

The mathematical input is the identity \(L(\Delta) = Z(\Delta^{\mathrm{rev}})\): the head of
\(\rho\nu_\rho^a \times \cdots \times \rho\nu_\rho^b\) is the socle of the product of the same
members in decreasing order. With it, the Jacquet module of \(L(\Delta)\) along the cuspidal
shape of \(\Delta\) is the metaplectic tensor product of the members in decreasing order
(Kaplan–Lapid–Zou, Proposition 7.2), and the word arguments of Mínguez and Sécherre (2013, §5.5)
for \(Z(\Delta_1) \times \cdots \times Z(\Delta_k)\) apply to
\(L(\Delta_1) \times \cdots \times L(\Delta_k)\) with every segment word read in decreasing
order.

## Definitions

- `KPHeadIsReversedSocle hn hA K H c D ε`: the proposition that for every cuspidal segment
  \(\Delta\), central character \(\omega\) and representation \(L\), if \(L\) is a head
  \(L(\Delta)_\omega\) (`IsKPSegmentHead`) then \(L\) is a socle
  \(Z(\Delta^{\mathrm{rev}})_\omega\) of the reversed segment (`IsKPSegmentSocle` of
  `Δ.val.reverse`). It is used as a hypothesis on the family.
- `KPCuspidalSegment.weakWordDown Δ`: the list \([\rho\nu_\rho^b], \dots, [\rho\nu_\rho^a]\) of
  the weak classes of the members of \(\Delta\) in decreasing order; its \(i\)-th letter is
  `Δ.memberWeakClass (ℓ - 1 - i)`.
- `KPMultisegmentOrdering.headSegmentWords d`: the list of the words
  `(d.segments i).weakWordDown`, in the order of \(d\).
- `KPMultisegmentOrdering.cuspidalFactorsDown d`: the family on the cuspidal shape
  `d.cuspidalShape` whose entry at the \(j\)-th subblock of block \(i\) is the member of
  \(\Delta_i\) at the position \(\ell_i - 1 - j\). It lists the members of the segments, segment
  after segment, each segment in decreasing order. (`d.cuspidalFactors` lists them with each
  segment in increasing order.)

## Statements

For the general family:

- `KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet hrev hskew hrad hdiag hmap Δ ω L
  hL m'`: assume `KPHeadIsReversedSocle`, that \(H\) is skew-symmetric (`hskew`), that the
  elements \(x\) with \(H(x, \cdot) = 1\) are the \(n\)-th powers (`hrad`), that the cocycles
  restrict to `torusPairing H c` on diagonal matrices (`hdiag`), and that a comparison is given
  for every positive rank and shape (`hmap`). If \(L\) is a head \(L(\Delta)_\omega\), then the
  normalized Jacquet module of \(L\) along `Δ.val.shape` is the metaplectic tensor product of
  `Δ.val.factorsDown` for the character \(\omega\), for every comparison `m'`. This is the
  full-word formula of Kaplan–Lapid–Zou, Proposition 7.2, for \(L(\Delta)\).
- `KPMultisegmentOrdering.weakClass_eq_memberWeakClass_of_refinedJacquet_head`: assume the
  hypotheses of the previous item, `KPTensorFactorsFor` (a metaplectic tensor product determines
  the weak classes of its factors) and that the comparisons have trivial cochains (`hcochain`).
  Let \(\tau_B\) be a metaplectic tensor product of heads \(L(\Delta_i)\) on `d.shape`, and let
  \(X\) be a metaplectic tensor product of irreducible \(\alpha_k\) on the cuspidal shape of
  \(d\). If some morphism from the refined Jacquet module of \(\tau_B\) along
  `d.cuspidalRefinement` to \(X\) is nonzero, then the factor of \(\alpha\) at the \(j\)-th
  subblock of block \(i\) is weakly equivalent to the member of \(\Delta_i\) at the position
  \(\ell_i - 1 - j\).
- `KPMultisegmentOrdering.cuspidalJacquetWord_isWordInterleaving_head`: with the same
  hypotheses, let \(d\) be an ordering of rank \(N d_0\) whose segments all have cuspidal rank
  \(d_0 > 0\) (`hrank`), with \(N > 0\), and suppose `d.IsCosocleProduct ω P`. Let \(\tau\) be a
  metaplectic tensor product, on the uniform shape \((d_0, \dots, d_0)\), of irreducible
  quasicuspidal \(\pi_0, \dots, \pi_{N-1}\). If some morphism from the normalized Jacquet module
  of \(P\) along the uniform shape to \(\tau\) is nonzero, then the word
  \([\pi_0], \dots, [\pi_{N-1}]\) is an interleaving (`Langlands.Combinatorics.IsWordInterleaving`)
  of `d.headSegmentWords`.
- `KPMultisegmentOrdering.cuspidalFamilyDown_heq`, `nestedRankRep_cuspidalFamilyDown`: the entry
  of `d.cuspidalFactorsDown` at position `d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩`
  is `(d.segments i).val.member (ℓᵢ - 1 - j)`, and the entries inside block \(i\)
  (`nestedRankRep`) form `(d.segments i).val.factorsDown`.
- `KPMultisegmentOrdering.cuspidalFamilyDown_isIrreducible`,
  `cuspidalFamilyDown_isKPQuasicuspidal`: the entries of `d.cuspidalFactorsDown` are irreducible
  and quasicuspidal.
- `KPMultisegmentOrdering.exists_injective_kpLeviInduction_of_isCosocleProduct`: assume
  `KPHeadIsReversedSocle`, `hskew`, `hrad`, `hdiag`, `hmap` and `hcochain`. Let \(d\) be an
  ordering of positive rank \(r\) whose cuspidal shape has at least one block, let
  `d.IsCosocleProduct ω P`, and let \(I\) be a root subset contained in the root subset of
  `d.shape` whose shape (`kpRootShape r I`) is the cuspidal shape of \(d\). Then there is a
  metaplectic tensor product \(X\) of `d.cuspidalFactorsDown` on the cuspidal shape, for the
  comparison `hmap r hr _` and the character \(\omega\), such that \(P\), read on the whole
  covered group (`kpWholeLeviEquiv`), has an injective morphism to the normalized induction
  (`kpLeviInduction`) from the standard covered Levi of \(I\) of the reading of \(X\)
  (`kpShapeLeviEquiv`).

For the Hilbert-pairing family (the covers
`(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)` with \(H\)
the Hilbert pairing `KTheory.hilbertNormResiduePairing hζ` or its inverse, and
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`):

- `kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε`: `KPHeadIsReversedSocle`
  holds.

## Proof

**`kpHeadIsReversedSocle_hilbertFamily`.** A cuspidal segment is a segment with an irreducible
quasicuspidal base whose step is a reducibility exponent of the base; this is exactly the input of
`KPSegment.reverse_isKPSegmentSocle_of_kpHead` (module `KPSegmentJacquetProof`).

**`isGenuineMetaplecticTensorProduct_headJacquet`.** By `KPHeadIsReversedSocle`, \(L\) is a
socle \(Z(\Delta^{\mathrm{rev}})_\omega\). `KPSegment.socle_fullWord` for the reversed segment
(whose step is negative; the statement covers both signs) says that the Jacquet module along the
shape of \(\Delta^{\mathrm{rev}}\), which is `Δ.val.shape`, is the metaplectic tensor product of
the factors of \(\Delta^{\mathrm{rev}}\); these are `Δ.val.factorsDown` by
`KPSegment.reverse_factors`.

**`weakClass_eq_memberWeakClass_of_refinedJacquet_head`.** The proof of
`weakClass_eq_memberWeakClass_of_refinedJacquet` (module `KPMultisegmentJacquetWords`), with the
Jacquet module of \(L(\Delta_i)\) given by `isGenuineMetaplecticTensorProduct_headJacquet` in place
of that of \(Z(\Delta_i)\). `exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient`
gives irreducible \(\alpha'\) such that \(X\) is a metaplectic tensor product of \(\alpha'\) and,
in each block \(i\), a metaplectic tensor product \(Z_i\) of the factors of \(\alpha'\) in block
\(i\) is a subquotient of the Jacquet module of \(L(\Delta_i)\). That Jacquet module is irreducible,
so it is isomorphic to \(Z_i\) (`CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient`).
`KPTensorFactorsFor` in block \(i\), against `Δᵢ.val.factorsDown`, and on the cuspidal shape,
between \(\alpha\) and \(\alpha'\), identifies the weak classes; `nestedRankRep_heq` and
`kpWeakClassOf_congr` match the positions.

**`cuspidalJacquetWord_isWordInterleaving_head`.** The proof of
`cuspidalJacquetWord_isWordInterleaving`: the ordering is nonempty since its rank is positive; the
cuspidal shape of \(d\) is the uniform shape; `exists_blockShuffle_refinedJacquet_ne_zero` gives a
block shuffle \(e\); by `weakClass_eq_memberWeakClass_of_refinedJacquet_head` the letter at
position \(e(\varphi(i, j))\) is \([\rho_i\nu_{\rho_i}^{a_i + \ell_i - 1 - j}]\), the \(j\)-th
letter of the decreasing word of \(\Delta_i\); the order condition of the block shuffle makes
\(j \mapsto e(\varphi(i, j))\) strictly increasing, and `IsWordInterleaving.of_shuffle` concludes.

**`cuspidalFamilyDown_heq`.** Both sides are the member at the position given by
`(d.shape.flattenBlockEquiv d.cuspidalRefinement).symm` of the flattened index, which is
\(\langle i, j \rangle\) (`Equiv.symm_apply_apply`); the remaining identification is
definitional.

**`exists_injective_kpLeviInduction_of_isCosocleProduct`.** The proof of
`exists_injective_kpLeviInduction_of_isSocleProduct` (module `KPMultisegmentWordRecognition`),
with heads in place of socles. Each head \(L(\Delta_i)\) is irreducible (first component of
`IsIrreducibleHead`), and its Jacquet module along `d.cuspidalRefinement i` is the metaplectic
tensor product of `nestedRankRep … d.cuspidalFactorsDown i = Δᵢ.val.factorsDown`
(`isGenuineMetaplecticTensorProduct_headJacquet`). `exists_refinedCoveredInduction_tensor_embedding`
gives \(X\) and an injective morphism from \(\tau_B\) to the refined induction of \(X\). The
normalized induction along `d.shape`, the shape isomorphism `kpNormalizedInductionShapeIso`, the
identification `refinedCoveredInductionKPLeviIso`, exactness of `kpLeviInduction`
(`kpLeviInduction_mapsShortExactIntertwiners`) and induction in stages
(`kpLeviParabolicStages`) give the injective morphism.

The private helpers `heq_apply_of_shape_eq'` and `index_zero_of_shape_eq'` transport families and
block positions along an equality of shapes.

## Sources

- E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): Proposition 7.2 (printed p. 1082), the Jacquet modules of \(Z(\Delta)_\omega\) and
  \(L(\Delta)_\omega\); Theorem 7.5 (printed p. 1084), which uses the products of heads
  \(L(\Delta_1) \times \cdots \times L(\Delta_k)\).
- A. Mínguez, V. Sécherre, *Représentations banales de \(\mathrm{GL}_m(D)\)*, Compos. Math. 149
  (2013), §5.5 (printed p. 692): the cuspidal words of the Jacquet modules of products of segment
  representations.
