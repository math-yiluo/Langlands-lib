# The irreducible socle of an ordered product of segment socles

Module `Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleMultiplicityOne`.

## Setting

The setting is that of `KPMultisegmentClassificationStatement`: \(F\) is a nonarchimedean local
field, \(n > 0\) is invertible in \(F\) and \(F\) contains a primitive \(n\)-th root of unity,
\(H\) is the Hilbert pairing `KTheory.hilbertNormResiduePairing` or its inverse, \(c\) is an
integer, and for every \(s\) the cover \(\widetilde G_s\) of \(\mathrm{GL}_s(F)\) is given by the
cocycle

```text
G s = (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c),
```

where `ψ s` is a character of the kernel of the Steinberg projection with
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`. `D s` is a local splitting giving \(\widetilde G_s\)
its topology and \(\varepsilon\) is a faithful character of the \(n\)-th roots of unity; all
representations are genuine for \(\varepsilon\). This is the family called the Hilbert-pairing
family in the names of the declarations (suffix `_hilbertFamily`).

For a positive-rank ordering \(d\) of a multisegment (`KPMultisegmentOrdering`, segments
\(\Delta_1, \dots, \Delta_k\)), `d.IsSocleProduct ω P` says that \(P\) is isomorphic to the
ordered product \((Z(\Delta_1) \times \cdots \times Z(\Delta_k))_\omega\): the normalized
induction along `d.shape` of a metaplectic tensor product, for the central character \(\omega\),
of the representations \(Z(\Delta_i)\) (`IsKPSegmentSocle`). For the empty ordering in rank zero,
the predicate gives the one-dimensional product with central character \(\omega\).

## Declarations

* `Langlands.Classification.isIrreducibleSocle_of_multiplicity hD j hj hA hiso`: for smooth complex
  representations of a topological group, let \(D\) be irreducible with an injective intertwining
  map `j : D ⟶ A`, let \(D\) occur in \(A\) with Jordan–Hölder multiplicity one, and let every
  irreducible subrepresentation of \(A\) be isomorphic to \(D\). Then \(D\) is the irreducible
  socle of \(A\) (`Classification.IsIrreducibleSocle`). Proof: by
  `Classification.multiplicityOneSocleCore`, applied to the forgetful functor `SmoothRep.toRep`,
  all irreducible subrepresentations of \(A\) have the same image in \(A\); a representation
  isomorphic to \(D\) has multiplicity one in \(D\) by `simpleMultiplicityOne` in
  `Langlands.Representation.Classification.ExactImageEndpoints`.
* `KPMultisegmentOrdering.rank_eq_of_hasCommonLastClass hx i`: if all segments of an ordering
  have last weak class \(x\) (`HasCommonLastClass x`), every segment has cuspidal rank `x.1`,
  since a weak class records the cuspidal rank as its first component.
* `KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonLastClass_hilbertFamily`: let \(d\) be
  an ordering of positive rank \(s\) whose segments all have last weak class \(x\), and let \(P\)
  be an irreducible product of the \(Z(\Delta_i)\) along \(d\). Then \(P\) satisfies the tail
  condition `KPJacquetTailAvoids P T` of Kaplan–Lapid–Zou, Lemma 5.8, for every multiset \(T\) of
  weak classes not containing \(x\). Proof: all segments have rank `x.1`, so \(s\) is `x.1` times
  the total length \(N\) of the segments; after rewriting \(s\) as \(N \cdot\) `x.1` this is
  `KPMultisegmentOrdering.kpJacquetTailAvoids_of_isSocleProduct` of the module
  `KPSegmentGroupJacquetTail`, with the block data of the Hilbert-pairing family
  (`kpTensorFactorsFor_of_kp`, `kpHilbertPairing_skew`, `kpHilbertPairing_radical`,
  `kpHilbertFamily_diag`, `kpHilbertFamilyBlockMapData`).
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_hilbertFamily`: under the same
  hypotheses, every weak cuspidal support \(T\) of \(P\) (`IsKPWeakCuspidalSupport`) is the
  multiset of the letters of the cuspidal word `d.cuspidalWord`, that is, of the weak classes of
  all members of all segments of \(d\). Proof: `isKPWeakCuspidalSupport_eq_of_isSocleProduct` of
  the module `KPSegmentGroupJacquetTail`.
* `KPMultisegmentOrdering.exists_irreducibleSocle_of_isSocleProduct_hilbertFamily hS hassoc hone
  hcomm htwo hunl hmult hr d hd ω P hP`: the socle half of clause 5 of
  `KPMultisegmentClassificationAtRank` (module `KPMultisegmentClassificationStatement`), that is,
  of the assertion of Kaplan–Lapid–Zou, Theorem 7.5, that
  \(Z(\mathfrak m)_\omega = \mathrm{soc}(\zeta(\mathfrak m)_\omega)\) is irreducible and occurs
  with multiplicity one in \(\mathrm{JH}(\zeta(\mathfrak m)_\omega)\). It assumes the
  propositions
  - `KPSegmentSocleHeadStatement` (the representations \(Z(\Delta)\) and \(L(\Delta)\)),
  - `KPProductAssociativityStatement`, `KPOneBlockProductStatement` and
    `KPIrreducibleProductCommutationStatement` (associativity of products, induction along one
    block, commutation of irreducible products),
  - `KPTwoSegmentProductStatement` (Kaplan–Lapid–Zou, Proposition 7.4),
  - `KPUnlinkedProductIrreducibilityStatement` (irreducibility of products of pairwise weakly
    unlinked segments), and
  - `KPProductMultiplicityOneStatement` (Kaplan–Lapid–Zou, Lemma 5.8).

  Let \(d\) be an ordering of positive rank \(r\) in which no segment weakly precedes a later one
  (`IsPrecedenceOrdered`), \(\omega\) a character of the centre of \(\widetilde G_r\) and \(P\)
  a representation with `d.IsSocleProduct ω P`. Then there is a genuine representation \(Z\) of
  \(\widetilde G_r\) such that \(Z\) is the irreducible socle of \(P\), \(Z\) occurs in \(P\) with
  Jordan–Hölder multiplicity one, and the centre acts on \(Z\) by \(\omega\).
* `KPMultisegmentSocleMultiplicityOneAtRank H hn hA c hc ψ D ε r` (definition, a proposition):
  the socle half of clause 5 of `KPMultisegmentClassificationAtRank` in rank \(r\), written
  exactly as in that clause: for every ordering \(d\) of rank \(r\) with `IsPrecedenceOrdered`,
  every character \(\omega\) of the centre of \(\widetilde G_r\) and every \(P\) with
  `d.IsSocleProduct ω P`, there is a genuine \(Z\) that is the irreducible socle of \(P\), has
  Jordan–Hölder multiplicity one in \(P\) and has central character \(\omega\)
  (`Classification.HasScalarCharacter` for the inclusion of the centre).
* `kpMultisegmentSocleMultiplicityOneAtRank_hilbertFamily hS hassoc hone hcomm htwo hunl hmult
  hr`: under the same seven propositions, `KPMultisegmentSocleMultiplicityOneAtRank` holds in
  every rank \(r > 0\). Proof: `exists_irreducibleSocle_of_isSocleProduct_hilbertFamily`, applied
  to each \(d\), \(\omega\) and \(P\).

## Proof of the main theorem

1. *Grouping.* `KPMultisegmentOrdering.exists_lastClassGrouping` (module
   `KPMultisegmentLastClassGrouping`) gives a block shape \(C\) of \(r\), orderings \(e_i\) and
   weak classes \(x_i\) such that the concatenation `flatten C e` orders the same multisegment as
   \(d\), satisfies `IsPrecedenceOrdered`, all segments of \(e_i\) have last weak class \(x_i\),
   and for \(i < j\) the class \(x_i\) is the class of no member of a segment of \(e_j\).
2. *Comparison with the grouped product.* The ordering \(d\) is compatible with \(\omega\)
   (`IsSocleProduct.isCompatible`); compatibility depends only on the weak labels of the
   multisegment (`isCompatible_iff_of_weakEquivalence_hilbertFamily`), so `flatten C e` is
   compatible too, and `exists_socleProduct_hilbertFamily` gives a product \(Q\) along it. The two
   orderings have the same segments and both satisfy `IsPrecedenceOrdered`, so
   `products_iso_of_sameSegments_hilbertFamily_of_statements` (clause 4 of Theorem 7.5, which uses
   `htwo`) gives \(P \cong Q\).
3. *The group products are irreducible.* For each group, `exists_isProductOf` gives a product
   \(X_i\) of the \(Z(\Delta)\) along \(e_i\) for some central character. Two segments of one group
   have the same last weak class, hence are not weakly linked
   (`KPCuspidalSegment.not_isWeaklyLinked_of_lastWeakClass_eq`, with
   `kpHilbertFamily_reducibilityExponentUnique`), so \(X_i\) is irreducible by `hunl`.
4. *The grouped product as an induction.* `exists_isProductOf_flatten_iff` (with associativity
   in the form `kpProductAssociativityProperty_hilbertFamily`) gives a metaplectic tensor product
   \(\tau_C\) of the \(X_i\) along \(C\) for \(\omega\) and an isomorphism
   \(Q \cong i_C(\tau_C)\).
5. *The tail condition.* Let \(i\) be a block and \(T_j\), \(j > i\), weak cuspidal supports of
   the \(X_j\). Each \(T_j\) is the multiset of the letters of the cuspidal word of \(e_j\)
   (`isKPWeakCuspidalSupport_eq_cuspidalWord_hilbertFamily`), which does not contain \(x_i\) by
   step 1. Hence \(x_i \notin \sum_{j > i} T_j\), and
   `kpJacquetTailAvoids_of_hasCommonLastClass_hilbertFamily` gives the tail condition for \(X_i\).
6. *Lemma 5.8.* `hmult` applied to the \(X_i\) and \(\tau_C\) gives an irreducible
   subrepresentation \(Y\) of \(i_C(\tau_C)\), of multiplicity one, to which every irreducible
   subrepresentation is isomorphic; by `Langlands.Classification.isIrreducibleSocle_of_multiplicity` it is
   the irreducible socle of \(i_C(\tau_C)\). It is genuine as a subrepresentation of a genuine
   representation (`GenuineSmoothRep.property_of_injective`).
7. *Transport.* Along the equivalence \(i_C(\tau_C) \cong P\) obtained from steps 2 and 4, the
   irreducible socle (`Classification.IsIrreducibleSocle.of_equiv`) and the multiplicity
   (`equivJordanHolderMultiplicityTransport`) pass to \(P\). The centre acts on \(P\) by
   \(\omega\) (`IsProductOf.hasCentralCharacter`), hence on its subrepresentation \(Z\)
   (`Classification.HasScalarCharacter.of_injective`).

## Sources

* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): Theorem 7.5 (printed p. 1084), the assertion that
  \(Z(\mathfrak m)_\omega = \mathrm{soc}(\zeta(\mathfrak m)_\omega)\) is irreducible and occurs
  with multiplicity one in \(\mathrm{JH}(\zeta(\mathfrak m)_\omega)\), which the paper proves as in
  Mínguez–Sécherre 2013, §5.3; Lemma 5.8 (printed p. 1071); Proposition 7.4 (printed p. 1083).
* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3 (printed p. 690): the segments are grouped by their final extremity ((5.2)–(5.4); by (5.4)
  the final extremity of a group is a member of no segment of a later group), the tensor product
  \(\pi_0\) of the products of the groups is irreducible by Théorème 5.2 ((5.6)), it occurs with
  multiplicity one in the Jacquet module of the full product (Lemme 5.6, from their
  Proposition 2.1), and the full product has a unique irreducible subrepresentation, of
  multiplicity one (Proposition 5.7 (1)). The proof above follows this route, with the weak
  classes of the last members in place of final extremities and Kaplan–Lapid–Zou, Lemma 5.8 in
  place of Proposition 2.1.
