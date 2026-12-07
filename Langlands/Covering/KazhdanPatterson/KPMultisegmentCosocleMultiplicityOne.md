# The irreducible cosocle of an ordered product of segment heads

Module `Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleMultiplicityOne`.

## Setting

The setting is that of `KPMultisegmentClassificationStatement` and of the module
`KPMultisegmentSocleMultiplicityOne`: \(F\) is a nonarchimedean local field, \(n > 0\) is
invertible in \(F\) and \(F\) contains a primitive \(n\)-th root of unity, \(H\) is the Hilbert
pairing `KTheory.hilbertNormResiduePairing` or its inverse, \(c\) is an integer, and for every
\(s\) the cover \(\widetilde G_s\) of \(\mathrm{GL}_s(F)\) is given by the cocycle

```text
G s = (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c),
```

where `ψ s` is a character of the kernel of the Steinberg projection with
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`. `D s` is a local splitting giving \(\widetilde G_s\)
its topology and \(\varepsilon\) is a faithful character of the \(n\)-th roots of unity; all
representations are genuine for \(\varepsilon\). This is the family called the Hilbert-pairing
family in the names of the declarations (suffix `_hilbertFamily`).

For an ordering \(d\) of a multisegment of positive rank (`KPMultisegmentOrdering`, segments
\(\Delta_1, \dots, \Delta_k\)), `d.IsCosocleProduct ω Q` says that \(Q\) is isomorphic to the
ordered product \((L(\Delta_1) \times \cdots \times L(\Delta_k))_\omega\): the normalized
induction along `d.shape` of a metaplectic tensor product, for the central character \(\omega\),
of the segment heads \(L(\Delta_i)\) (`IsKPSegmentHead`).

## Declarations

* `Langlands.Classification.isIrreducibleHead_of_multiplicity hE q hq hA hiso`: for smooth complex
  representations of a topological group, let \(E\) be irreducible with a surjective
  intertwining map `q : A ⟶ E`, let \(E\) occur in \(A\) with Jordan–Hölder multiplicity one, and
  let every irreducible quotient of \(A\) be isomorphic to \(E\). Then \(E\) is the irreducible
  head (cosocle) of \(A\) (`Classification.IsIrreducibleHead`). Proof: by
  `Classification.multiplicityOneHeadCore`, applied to the forgetful functor `SmoothRep.toRep`,
  all irreducible quotients of \(A\) have the same kernel; a representation isomorphic to \(E\)
  has multiplicity one in \(E\) by `simpleMultiplicityOne`. This is the quotient counterpart of
  `Langlands.Classification.isIrreducibleSocle_of_multiplicity` in `Langlands.Representation.Classification.ExactImageEndpoints`.
* `exists_kpTensor_of_reverse B hB hr hskew hrad htorus π hirr m hm m' hm' ω τ' hτ'`: for the
  Kazhdan–Patterson covers of a family whose pairing \(H\) is skew (`hskew`), has radical the
  \(n\)-th powers (`hrad`) and agrees with `torusPairing H c` on the diagonal torus (`htorus`),
  let \(B\) be a block shape of \(r > 0\) and \(\pi_i\) irreducible genuine representations of
  the blocks. If the \(\pi_{\bar\imath}\), with \(\bar\imath\) = `i.rev`, have a metaplectic tensor
  product \(\tau'\) along the reversed shape `B.reverse` for the central character \(\omega\),
  then the \(\pi_i\) have a metaplectic tensor product \(\tau\) along \(B\) for \(\omega\). Proof:
  by `kpTensor_centralCharacter_values`, \(\omega\) is genuine and its value at the lift of the
  scalar matrix \(a^n\) is the product over the blocks of the scalar power values of the factors
  (`kpScalarPowerValue`); this product does not depend on the order of the factors
  (`Equiv.prod_comp` for `Fin.revPerm`), and `exists_kpTensor_of_centralCharacter_values` gives
  \(\tau\) from these two properties.
* `KPMultisegmentOrdering.rank_eq_of_hasCommonFirstClass hy i`: if all segments of an ordering
  begin with a member of the weak class \(y\) (`HasCommonFirstClass y`), every segment has
  cuspidal rank `y.1`, since a weak class records the cuspidal rank as its first component.
* `KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonFirstClass_hilbertFamily`: let \(d\)
  be an ordering of positive rank \(s\) whose segments all begin with a member of the weak class
  \(y\), and let \(P\) be an irreducible product of the \(L(\Delta_i)\) along \(d\)
  (`d.IsCosocleProduct ω P`). Then \(P\) satisfies the tail condition `KPJacquetTailAvoids P T`
  of Kaplan–Lapid–Zou, Lemma 5.8, for every multiset \(T\) of weak classes not containing \(y\).
  Proof: all segments have rank `y.1`, so \(s\) is `y.1` times the total length \(N\) of the
  segments; after rewriting \(s\) as \(N \cdot\) `y.1` this is
  `KPMultisegmentOrdering.kpJacquetTailAvoids_of_isCosocleProduct` of the module
  `KPSegmentGroupHeadJacquetTail`, with `kpHeadIsReversedSocle_hilbertFamily` (each head is the
  socle of the reversed segment product) and the block data of the Hilbert-pairing family
  (`kpTensorFactorsFor_of_kp`, `kpHilbertPairing_skew`, `kpHilbertPairing_radical`,
  `kpHilbertFamily_diag`, `kpHilbertFamilyBlockMapData`).
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_head_hilbertFamily`: under the
  same hypotheses, every weak cuspidal support \(T\) of \(P\) (`IsKPWeakCuspidalSupport`) is the
  multiset of the letters of the cuspidal word `d.cuspidalWord`, that is, of the weak classes of
  all members of all segments of \(d\). Proof:
  `isKPWeakCuspidalSupport_eq_cuspidalWord_of_isCosocleProduct` of the module
  `KPSegmentGroupHeadJacquetTail`.
* `KPMultisegmentOrdering.exists_irreducibleHead_of_isCosocleProduct_hilbertFamily hS hassoc
  hone hcomm htwo hunl hmult hr d hd ω Q hQ`: the cosocle half of clause 5 of
  `KPMultisegmentClassificationAtRank` (module `KPMultisegmentClassificationStatement`), that is,
  of the assertion of Kaplan–Lapid–Zou, Theorem 7.5, that
  \(\mathrm{cos}(\lambda(\mathfrak m)_\omega)\) is irreducible and occurs with multiplicity one
  in \(\mathrm{JH}(\lambda(\mathfrak m)_\omega)\). It assumes the same seven propositions as the
  socle half (`exists_irreducibleSocle_of_isSocleProduct_hilbertFamily`):
  - `KPSegmentSocleHeadStatement` (the representations \(Z(\Delta)\) and \(L(\Delta)\)),
  - `KPProductAssociativityStatement`, `KPOneBlockProductStatement` and
    `KPIrreducibleProductCommutationStatement` (associativity of products, induction along one
    block, commutation of irreducible products),
  - `KPTwoSegmentProductStatement` (Kaplan–Lapid–Zou, Proposition 7.4),
  - `KPUnlinkedProductIrreducibilityStatement` (irreducibility of products of pairwise weakly
    unlinked segments), and
  - `KPProductMultiplicityOneStatement` (Kaplan–Lapid–Zou, Lemma 5.8).

  Let \(d\) be an ordering of positive rank \(r\) in which no segment weakly precedes a later one
  (`IsPrecedenceOrdered`), \(\omega\) a character of the centre of \(\widetilde G_r\) and \(Q\)
  a representation with `d.IsCosocleProduct ω Q`. Then there is a genuine representation \(L\)
  of \(\widetilde G_r\) such that \(L\) is the irreducible head of \(Q\), \(L\) occurs in \(Q\)
  with Jordan–Hölder multiplicity one, and the centre acts on \(L\) by \(\omega\).
* `KPMultisegmentCosocleMultiplicityOneAtRank H hn hA c hc ψ D ε r` (definition, a
  proposition): the cosocle half of clause 5 of `KPMultisegmentClassificationAtRank` in rank
  \(r\), written exactly as in that clause: for every ordering \(d\) of rank \(r\), every
  character \(\omega\) of the centre of \(\widetilde G_r\) with `d.IsPrecedenceOrdered` and every
  \(Q\) with `d.IsCosocleProduct ω Q`, there is a genuine \(L\) that is the irreducible head of
  \(Q\), has Jordan–Hölder multiplicity one in \(Q\) and has central character \(\omega\)
  (`Classification.HasScalarCharacter` for the inclusion of the centre).
* `kpMultisegmentCosocleMultiplicityOneAtRank_hilbertFamily hS hassoc hone hcomm htwo hunl hmult
  hr`: under the same seven propositions, `KPMultisegmentCosocleMultiplicityOneAtRank` holds in
  every rank \(r > 0\). Proof: `exists_irreducibleHead_of_isCosocleProduct_hilbertFamily`,
  applied to each \(d\), \(\omega\) and \(Q\).

## Proof of the main theorem

1. *Grouping.* `KPMultisegmentOrdering.exists_firstClassGrouping` (module
   `KPMultisegmentFirstClassGrouping`) gives a block shape \(B\) of \(r\), orderings \(e_i\) and
   weak classes \(y_i\) such that the concatenation \(d'\) = `flatten B.reverse (fun i => e i.rev)`
   of the groups in the reverse order of \(B\) orders the same multisegment as \(d\) and
   satisfies `IsPrecedenceOrdered`, all segments of \(e_i\) begin with a member of class
   \(y_i\), and for \(i < j\) the class \(y_i\) is the class of no member of a segment of
   \(e_j\).
2. *Comparison with the regrouped product.* The ordering \(d\) is compatible with \(\omega\)
   (`IsCosocleProduct.isCompatible`); compatibility depends only on the weak labels of the
   multisegment (`isCompatible_iff_of_weakEquivalence_hilbertFamily`), so \(d'\) is compatible
   too, and `exists_cosocleProduct_hilbertFamily` gives a product \(Q'\) of the heads along
   \(d'\). The two orderings have the same segments and both satisfy `IsPrecedenceOrdered`, so
   the second part of `products_iso_of_sameSegments_hilbertFamily_of_statements` (clause 4 of
   Theorem 7.5, which uses `htwo`) gives \(Q \cong Q'\).
3. *The group products are irreducible.* For each group, `exists_isProductOf` (with the
   coherent choice of heads `isCoherent_isHeadRepresentation_hilbertFamily`) gives a product
   \(X_i\) of the \(L(\Delta)\) along \(e_i\) for some central character. Two segments of one
   group have first members of the same weak class, hence are not weakly linked
   (`KPCuspidalSegment.not_isWeaklyLinked_of_firstWeakClass_eq`, with
   `kpHilbertFamily_reducibilityExponentUnique`), so \(X_i\) is irreducible by `hunl`.
4. *The regrouped product as an opposite induction.* `exists_isProductOf_flatten_iff` (with
   associativity in the form `kpProductAssociativityProperty_hilbertFamily`), applied to the
   groups \(e_{\bar\imath}\) along `B.reverse`, gives a metaplectic tensor product \(\tau'\) of the
   \(X_{\bar\imath}\) along `B.reverse` for \(\omega\) and an isomorphism
   \(Q' \cong i_{B^{\mathrm{rev}}}(\tau')\). By `exists_kpTensor_of_reverse` the \(X_i\) have a
   metaplectic tensor product \(\tau\) along \(B\) for \(\omega\), and the second part of the
   reversed-product theorem `kpReversedProduct` gives
   \(i_{B^{\mathrm{rev}}}(\tau') \cong \bar\imath_B(\tau)\), where \(\bar\imath_B\) is the
   normalized induction from the opposite parabolic subgroup
   (`kpOppositeNormalizedInduction`).
5. *The tail condition.* Let \(i\) be a block and \(T_j\), \(j > i\), weak cuspidal supports of
   the \(X_j\). Each \(T_j\) is the multiset of the letters of the cuspidal word of \(e_j\)
   (`isKPWeakCuspidalSupport_eq_cuspidalWord_head_hilbertFamily`), which does not contain
   \(y_i\) by step 1. Hence \(y_i \notin \sum_{j > i} T_j\), and
   `kpJacquetTailAvoids_of_hasCommonFirstClass_hilbertFamily` gives the tail condition for
   \(X_i\).
6. *Lemma 5.8.* The third part of `hmult`, applied to the \(X_i\) and \(\tau\), gives an
   irreducible quotient \(Y\) of \(\bar\imath_B(\tau)\), of multiplicity one, to which every
   irreducible quotient is isomorphic; by `Langlands.Classification.isIrreducibleHead_of_multiplicity` it is
   the irreducible head of \(\bar\imath_B(\tau)\). It is genuine as a quotient of a genuine
   representation (`GenuineSmoothRep.property_of_surjective`).
7. *Transport.* Along the equivalence \(Q \cong \bar\imath_B(\tau)\) obtained from steps 2 and 4,
   the irreducible head (`Classification.IsIrreducibleHead.of_equiv`) and the multiplicity
   (`equivJordanHolderMultiplicityTransport`) pass to \(Q\). The centre acts on \(Q\) by
   \(\omega\) (`IsCosocleProduct.hasCentralCharacter`), hence on its quotient \(L\)
   (`Classification.HasScalarCharacter.of_surjective`).

## Sources

* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): Theorem 7.5 (printed p. 1084), the assertion that
  \(\mathrm{cos}(\lambda(\mathfrak m)_\omega)\) is irreducible and occurs with multiplicity one
  in \(\mathrm{JH}(\lambda(\mathfrak m)_\omega)\), which the paper proves as in Mínguez–Sécherre
  2013, §§5.2–5.3; Lemma 5.8 (printed p. 1071), whose third part concerns the opposite
  induction; Proposition 7.4 (printed p. 1083).
* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3 (printed pp. 690–691): for the socle of the product of the \(Z(\Delta)\), grouping by final
  extremity ((5.2)–(5.4)), irreducibility of the group products ((5.6)), multiplicity one in the
  Jacquet module (Lemme 5.6, from their Proposition 2.1), and the unique irreducible quotient of
  the product taken in the reverse order (Proposition 5.7 (2), Remarque 5.9). The proof above is
  the analogue of Proposition 5.7 (2) for the product of the heads \(L(\Delta)\): the segments are
  grouped by the weak class of their first members, the product along the reversed grouping is
  compared with an opposite induction, and Kaplan–Lapid–Zou, Lemma 5.8 replaces Proposition 2.1.
