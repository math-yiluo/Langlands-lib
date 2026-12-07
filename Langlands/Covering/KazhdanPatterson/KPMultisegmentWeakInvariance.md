# Zelevinsky socles and Langlands heads depend only on the weak class of a multisegment

For an ordering \(d\) of a multisegment \(m\) of cuspidal segments and a central character \(\omega\), `d.IsZelevinskySocle ω X` says that \(d\) is allowed (`IsPrecedenceOrdered`: no segment weakly precedes a later one) and that \(X\) is the irreducible socle of a product `d.IsSocleProduct ω Q` of the representations \(Z(\Delta_i)\). This is a realization of \(Z(m)_\omega\). Likewise `d.IsLanglandsHead ω X` says that \(d\) is allowed and \(X\) is the irreducible head of a product `d.IsCosocleProduct ω Q` of the representations \(L(\Delta_i)\), a realization of \(L(m)_\omega\) (Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Theorem 7.5).

The module proves, for the Hilbert-pairing family of covers, one half of the isomorphism criteria of Theorem 7.5: if \(m\) and \(m'\) are weakly equivalent, realizations of \(Z(m)_\omega\) and \(Z(m')_\omega\) with the same \(\omega\) are isomorphic, and so are realizations of \(L(m)_\omega\) and \(L(m')_\omega\). The two main theorems assume the following Library statements, which are not proved here:

- `KPSegmentSocleHeadStatement`, giving existence of the segment representations and hence of the products;
- `KPProductAssociativityStatement`, `KPOneBlockProductStatement`, `KPIrreducibleProductCommutationStatement` and `KPTwoSegmentProductStatement`, giving independence of the products from the allowed enumeration (`products_iso_of_sameSegments_hilbertFamily_of_statements`).

The other results of the module hold for an arbitrary family of covers, as in `KPMultisegmentOrdering`, under the hypotheses they state. Several of them assume `KPReducibilityExponentUnique`: every irreducible genuine base has at most one positive reducibility exponent.

## Definition

- `KPMultisegmentOrdering.IsPositionwiseWeaklyEquivalent d d₁`, for orderings \(d\) and \(d_1\) of the same rank: \(d\) and \(d_1\) have the same number of segments, and for each position \(i\) the segment of \(d\) at \(i\) is weakly equivalent to the segment of \(d_1\) at \(i\) (`KPCuspidalSegment.IsWeaklyEquivalent`). The notion is internal to the Library: it is the hypothesis under which the products along two orderings are compared factor by factor. It is stated for an arbitrary family of covers.

## Statements for an arbitrary family

- `KPCuspidalSegment.WeaklyPrecedes.of_isWeaklyEquivalent`: assume `KPReducibilityExponentUnique`. If \(\Delta_1\) weakly precedes \(\Delta_2\), \(\Delta_1\) is weakly equivalent to \(\Gamma_1\) and \(\Delta_2\) is weakly equivalent to \(\Gamma_2\), then \(\Gamma_1\) weakly precedes \(\Gamma_2\).
- `KPCuspidalSegment.IsSocleRepresentation.kpWeakClassOf_eq`: assume `KPReducibilityExponentUnique`, the skew-symmetry and radical identities of the pairing \(H\), and the formula `torusPairing H c` for the cocycles on diagonal units. Let \(\Delta\) and \(\Gamma\) be weakly equivalent cuspidal segments, and let \(X\) and \(Y\) be irreducible representations \(Z(\Delta)_\omega\) and \(Z(\Gamma)_{\omega'}\) for some central characters (`IsSocleRepresentation`). Then \(X\) and \(Y\) have the same weak class `kpWeakClassOf`.
- `KPCuspidalSegment.IsHeadRepresentation.kpWeakClassOf_eq`: the same for irreducible representations \(L(\Delta)_\omega\) and \(L(\Gamma)_{\omega'}\) (`IsHeadRepresentation`).
- `KPMultisegmentOrdering.IsSocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent`: same hypotheses on the family. Let \(d\) and \(d_1\) be position-wise weakly equivalent orderings of positive rank \(r\). If `d.IsSocleProduct ω P` and `d₁.IsSocleProduct ω P₁`, then \(P \cong P_1\).
- `KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent`: the same for the products of the representations \(L(\Delta_i)\): if `d.IsCosocleProduct ω Q` and `d₁.IsCosocleProduct ω Q₁`, then \(Q \cong Q_1\).
- `KPMultisegmentOrdering.exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent`: assume that cuspidal segments of the same rank with weakly equivalent bases have the same reducibility exponent. If the multisegments of the orderings \(d\) and \(d'\) of rank \(r\) are weakly equivalent, there is an ordering \(d_1\) of rank \(r\) with the multisegment of \(d'\) such that \(d\) and \(d_1\) are position-wise weakly equivalent.
- `KPMultisegmentOrdering.IsPrecedenceOrdered.of_isPositionwiseWeaklyEquivalent`: assume `KPReducibilityExponentUnique`. If \(d\) is allowed and \(d\) and \(d_1\) are position-wise weakly equivalent, then \(d_1\) is allowed.

## Statements for the Hilbert-pairing family

The setting is that of `KPMultisegmentEnumerationClause`. Let \(\zeta\) be a primitive \(n\)-th root of unity in \(F\), and let \(H\) be the Hilbert norm residue pairing or its inverse. For each rank \(s\), the cover \(\widetilde{\mathrm{GL}}_s\) is given by the cocycle `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)`, with local splitting `D s` and faithful coefficient character `ε`.

- `KPMultisegmentOrdering.nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily`: assume the five statements above. Let \(d\) and \(d'\) be orderings of rank \(r\), \(\omega\) a central character of the cover of rank \(r\), and suppose `d.IsZelevinskySocle ω X` and `d'.IsZelevinskySocle ω X'`. If `d.multisegment.IsWeaklyEquivalent d'.multisegment`, then \(X \cong X'\).
- `KPMultisegmentOrdering.nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily`: the same with `d.IsLanglandsHead ω X` and `d'.IsLanglandsHead ω X'`.

## Proof

**`WeaklyPrecedes.of_isWeaklyEquivalent`.** By definition, \(\Delta_1\) weakly precedes \(\Delta_2\) when some \(\delta\) weakly equivalent to \(\Delta_1\) precedes \(\Delta_2\). The weak equivalence \(\Delta_2 \sim \Gamma_2\) is realized by a determinant twist \(\chi\) carrying the support of \(\Delta_2\) to that of \(\Gamma_2\) (`IsWeaklyEquivalent.exists_determinantTwist_support`). The twist of \(\delta\) by \(\chi\) precedes \(\Gamma_2\): ordinary precedence \(\delta \prec \Delta_2\) is preserved by the determinant twist (`KPCuspidalSegment.Precedes.determinantTwist`), and ordinary precedence depends only on supports (`KPCuspidalSegment.Precedes.of_support_eq`), applied to the twisted precedence and the equality of the support of the twist of \(\Delta_2\) with that of \(\Gamma_2\). It is weakly equivalent to \(\delta\) (`isWeaklyEquivalent_of_determinantTwist_support`), hence to \(\Gamma_1\): weak equivalence is equality of labels (`KPCuspidalSegment.weakLabel_eq_iff`), so it is transitive and symmetric.

**`IsSocleRepresentation.kpWeakClassOf_eq`.** The constituent transfer `IsWeaklyEquivalent.constituents` turns \(X = Z(\Delta)_\omega\) into a representation \(Z(\Gamma)\), after transporting \(X\) along the equality of degrees. Two representations \(Z(\Gamma)\) are weakly equivalent (`IsSocleRepresentation.weaklyEquivalent`). The weak class is unchanged by the transport (`kpWeakClassOf_eq_of_heq`), and equal weak classes of irreducible representations of one cover are the same as weak equivalence (`KPIndexedWeakClass.of_eq_of_iff`).

**`IsHeadRepresentation.kpWeakClassOf_eq`.** The same argument, with the second component of `IsWeaklyEquivalent.constituents` (heads) and `IsHeadRepresentation.weaklyEquivalent`.

**`IsSocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent`.** Weakly equivalent segments have the same degree, so \(d\) and \(d_1\) have the same block shape. Both products are normalized inductions from tensor products of irreducible factors \(Z(\Delta_i)\) and \(Z(\Gamma_i)\), with the same ambient central character \(\omega\). The factors at each position have the same weak class (previous result). The normalized inductions are then isomorphic by `kpInduced_iso_of_weakBlockEquivalence`, after identifying the two shapes.

**`IsCosocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent`.** The same argument with the factors \(L(\Delta_i)\) and \(L(\Gamma_i)\), which are irreducible by `KPCuspidalSegment.head_isIrreducible`, and the previous head result.

**`exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent`.** By `KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq`, the lists of segment labels of \(d\) and \(d'\) are permutations of each other. `Langlands.Combinatorics.exists_forall₂_label_eq_of_map_perm` gives a list \(t\) with the labels of \(d\) position by position that is a permutation of the segments of \(d'\). The ordering \(d_1\) enumerates \(t\); its total degree is that of \(d'\). Equal labels are weak equivalence (`KPCuspidalSegment.weakLabel_eq_iff`).

**`IsPrecedenceOrdered.of_isPositionwiseWeaklyEquivalent`.** If the segment of \(d_1\) at \(i\) weakly preceded the one at \(j > i\), then by `WeaklyPrecedes.of_isWeaklyEquivalent` (with the symmetry `IsWeaklyEquivalent.symm_of_unique`) the segment of \(d\) at \(i\) would weakly precede the one at \(j\).

**`nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily`.** Let \(Q\) and \(Q'\) be the socle products along \(d\) and \(d'\) whose irreducible socles are \(X\) and \(X'\). It suffices to show \(Q \cong Q'\): the irreducible socles of isomorphic representations are isomorphic (private lemma `nonempty_iso_of_isIrreducibleSocle`).

- If \(r = 0\), both multisegments are empty (private lemma `multisegment_eq_zero_of_rank_eq_zero`), so they have the same segments. The enumeration clause `products_iso_of_sameSegments_hilbertFamily_of_statements` gives \(Q \cong Q'\).
- If \(r > 0\), the uniqueness of the reducibility exponent and the exponent hypothesis hold for this family (`kpHilbertFamily_reducibilityExponentUnique`, `kpHilbertFamily_exponent_eq`).
  1. Take \(d_1\) from `exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent`. It is allowed by `IsPrecedenceOrdered.of_isPositionwiseWeaklyEquivalent`.
  2. The product \(Q'\) makes \(d'\) compatible with \(\omega\) (`IsSocleProduct.isCompatible`). Since \(d_1\) and \(d'\) have the same multisegment, \(d_1\) is compatible as well (`isCompatible_iff_of_weakEquivalence_hilbertFamily`).
  3. `exists_socleProduct_hilbertFamily` gives a socle product \(P_1\) along \(d_1\) at \(\omega\). The enumeration clause gives \(P_1 \cong Q'\).
  4. `IsSocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent` gives \(Q \cong P_1\), with the pairing and torus identities `kpHilbertPairing_skew`, `kpHilbertPairing_radical` and `kpHilbertFamily_diag`.

**`nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily`.** The same argument for the cosocle products \(Q\) and \(Q'\) whose irreducible heads are \(X\) and \(X'\): irreducible heads of isomorphic representations are isomorphic (private lemma `nonempty_iso_of_isIrreducibleHead`, through `IsIrreducibleHead.nonempty_equiv_of_quotient`). Compatibility comes from `IsCosocleProduct.isCompatible`, the product along \(d_1\) from `exists_cosocleProduct_hilbertFamily`, the comparison of \(d_1\) with \(d'\) from the second component of the enumeration clause, and the comparison of \(d\) with \(d_1\) from `IsCosocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent`.

The private helpers `heq_ndrec`, `kpWeakClassOf_eq_iff`, `blockShape_mk_eq`, `shape_eq_of_forall_degree_eq` and `kpInduced_iso_of_shape_eq_of_weakClass` carry out the transports along equalities of ranks and of block shapes used above.
