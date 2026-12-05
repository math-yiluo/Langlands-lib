# The integer ratio of two positive reducibility points

Let \(\rho\) be an irreducible quasicuspidal genuine representation of the Kazhdan–Patterson
cover of \(\mathrm{GL}_r\), \(r > 0\), in the covered family `KPFamilyRep` with the Hilbert-symbol
comparison. Write \(\rho\nu^x\) for its real determinant twist `kpLineTwist x ρ`. This module
proves `kpIntegerRatioIrreducibility : KPIntegerRatioIrreducibilityStatement`: for a real \(s\) and
a positive integer \(k\), the numbers \(s\) and \(s(k + 1)\) are not both positive reducibility
points of \(\rho\) (`IsKPPositiveReducibilityPoint`).

## Combinatorics

- `reducibilityComparisonMean_integer`: at \(a = k + 1\), the mean of the comparison labels
  \(k + 1, k, \dots, 1, 0\) (`reducibilityComparisonMean`) is \((k + 1)/2\).
- `sum_kpIntegerFirstBlock_centered`: the exponents \(sk - si\), \(i < k\), have mean
  \(s(k + 1)/2\).
- `sum_kpIntegerSecondBlock_centered`: the exponents \(s(k + 1)\) and \(0\) have mean
  \(s(k + 1)/2\).

## Induction in stages of an embedding

`exists_unitarizable_embedding_kpLeviInduction_univ`: let \(I \subseteq K\) be root subsets for a
cover of \(\mathrm{GL}_r\). Let \(A\) be a nonzero unitarizable smooth representation of the
standard covered Levi of \(K\), and \(g\) an injective intertwiner from \(A\) into the normalized
induction of \(Y\) from the Levi of \(I\) to the Levi of \(K\). Then the normalized induction \(P\)
of \(A\) to the whole cover is nonzero (`nontrivial_kpLeviInduction_of_rank`) and unitarizable
(`kpLeviInduction_obj_isUnitarizable`). It embeds in the induction of \(Y\) to the whole cover.
Induction is exact (`kpLeviInduction_mapsShortExactIntertwiners`, with the continuity of the Levi
projection from `kpLeviParabolicGeometry`), so it carries \(g\) to an injective map. Induction in
stages (`kpLeviParabolicStages`) then identifies the target with the induction of \(Y\).

## The coarse family

On the shape \((kr, 2r)\) (`kpIntegerCoarseShape`, module `KPIntegerCoarseProduct`):

- `kpIntegerCoarseFamily hk h π₁ π₂`: the family with \(\pi_1\) on the block of size \(kr\) and
  \(\pi_2\) on the block of size \(2r\) (`blockPairFamily`).
- `kpIntegerCoarseFamily_forall`: a property of both factors holds on every block.
- `exists_kpIntegerCoarse_inner_tensor`: suppose the normalized Jacquet module of \(\pi_1\) along
  the uniform shape with \(k\) blocks of size \(r\) is a metaplectic tensor product of the line
  \(\rho\nu^{sk - si}\), \(i < k\), and that of \(\pi_2\) along the uniform shape with \(2\) blocks is
  one of \(\rho\nu^{s(k+1)}, \rho\). Then in each coarse block, the Jacquet module of the coarse
  factor along the refinement (`kpIntegerCoarseRefinement`) is a metaplectic tensor product of
  the nested blocks of `kpIntegerFineFamily`, for any comparison. This follows from
  `exists_isGenuineMetaplecticTensorProduct_of_heq_uniform` and the identification of the nested
  fine families.

## The unitarizable product

- `exists_kpIntegerCoarse_fine_embedding`: take \(\pi_1, \pi_2\) as above, irreducible, and a
  metaplectic tensor product \(A_\tau\) of \((\pi_1, \pi_2)\) on \((kr, 2r)\). Some metaplectic tensor
  product \(X'\) of the reordered integer comparison word
  \(\rho\nu^{sk}, \dots, \rho\nu^{s}, \rho\nu^{s(k+1)}, \rho\) on the uniform shape with \(k + 2\)
  blocks has the following property: the transport of \(A_\tau\) to the Levi of \((kr, 2r)\) embeds
  in the relative induction of the transport of \(X'\). The proof uses three results.
  `exists_refinedCoveredInduction_tensor_embedding` embeds \(A_\tau\) in the refined covered
  induction of a fine tensor \(X\). `exists_tensor_of_rootShape_eq` (module
  `KPAdjacentReducibility`) moves \(X\) to the uniform shape as \(X'\).
  `refinedCoveredInductionKPLeviIso` identifies the refined covered induction with the relative
  induction between root-subset Levis.
- `exists_unitarizable_kpIntegerProduct_embedding_of_blocks`: if moreover \(\pi_1, \pi_2\) are
  admissible and unitarizable, then some such \(X'\) has the following property: the induction of
  its transport to the whole cover contains a nonzero unitarizable subrepresentation \(P\). The
  tensor \(A_\tau\) exists with some central character
  (`exists_isGenuineMetaplecticTensorProduct_some_centralCharacter`). It is unitarizable
  because its factors are
  (`IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable`), and nonzero because it is
  irreducible. The previous two results then give \(P\).
- `exists_unitarizable_kpIntegerProduct_embedding`: let \(\rho\) have a central character of norm
  \(\lvert\det\rvert^{-s(k+1)/2}\), and let \(s > 0\) and \(s(k + 1)\) be reducibility points in the
  form of `HasReducibleTensorInduction` for \((\rho, \rho\nu^s)\) and \((\rho, \rho\nu^{s(k+1)})\).
  Then the conclusion of the previous result holds. The factors are the unitarizable socles of
  the two descending lines from `exists_unitarizable_descendingLine_block` (module
  `KPDescendingLineBlock`), with the centering sums above.

## The integer branch

`false_of_integer_reducibility_ratio`: if \(k > 0\) and \(s\), \(s(k + 1)\) are positive
reducibility points of \(\rho\), then `False`. The proof has the following steps.

1. **Centering.** `exists_kpLineTwist_centralCharacter_norm` gives a twist \(\rho_0 = \rho\nu^t\)
   with a central character \(\chi_0\) of norm \(\lvert\det\rvert^{-s(k+1)/2}\). The twist is again
   irreducible and quasicuspidal, and `hasReducibleTensorInduction_shift` moves both
   reducibility points to \(\rho_0\).
2. **The product.** `exists_unitarizable_kpIntegerProduct_embedding` gives the tensor \(X'\) of
   the reordered comparison word for \(\rho_0\) and a nonzero unitarizable \(P\) inside the induction
   of its transport \(A\).
3. **The socle.** `integerComparisonWordFamily_exists_socle` (module `KPIntegerComparisonSocle`)
   gives a regular central character of \(A\), finite length of the induction, and its irreducible
   socle \(V\). Every Jacquet profile of \(V\) puts the block of label \(k\) first and the block of
   label \(0\) last. The induction has finite length, so \(P\) does too
   (`hasFiniteLength_of_injective`). Then \(V\) embeds in \(P\)
   (`IsIrreducibleSocle.finiteLengthSubobjectEmbedding`) and is unitarizable
   (`IsUnitarizable.of_injective`).
4. **Genuineness.** `exists_genuine_of_injective_uniformInduction` makes \(V\) the transport of an
   irreducible, admissible, unitarizable genuine representation \(\pi'\) of the cover.
5. **Scalars.** The \(n\)-th power of the lifted uniformizer \(\varpi\) acts on the block of label
   \(x\) of \(X'\) by a scalar of norm \(b^{x - (k+1)/2}\), with
   \(b = \lvert\varpi^{nr}\rvert^s \in (0, 1)\) (`comparisonWordFamily_coverScalarPower_centeredNorm`,
   `IsGenuineMetaplecticTensorProduct.blockScalarPower_action`). The transport \(A\) is cuspidal
   (`isKPStandardCuspidal_pullback_of_tensor'`).
6. **Non-unitarizability.** For any two Jacquet profiles \(e, q\) of \(V\), the inverse norm of the
   last block of \(e\), \(b^{(k+1)/2}\), is below the norm of the first block of \(q\),
   \(b^{k - (k+1)/2}\), because \(k < k + 1\) and \(b < 1\). So
   `kp_not_isUnitarizable_of_uniformProfileNorms` (module `KPComparisonProfileObstruction`) shows
   that \(\pi'\) is not unitarizable, a contradiction.

`kpIntegerRatioIrreducibility` is this theorem in the form of
`KPIntegerRatioIrreducibilityStatement`.

The grouping of the two factors comes from the proof of Lapid and Mínguez, Appendix A,
Lemma A.3 (manuscript pp. 46–47), display (A.1). There, with \(k < a \le k + 1\), the socle
\(\sigma\) of the product of \(\rho\nu^a\) and the segment \(\rho\nu^k, \dots, \rho\) is a
subquotient of the product of the socle of the segment with labels \(k, \dots, 1\) and the socle
of the pair with labels \(a\) and \(0\). In their integer case \(a = k + 1\), this product of two
square-integrable representations is unitary and has an irreducible socle (it is SI), so it is
irreducible and equals \(\sigma\), the socle of the longer segment with labels
\(k + 1, \dots, 0\). That is impossible. The Lean proof does not make this identification. It uses
the grouped product only to show that the socle \(V\) of the reordered word is unitarizable. The
contradiction then comes from the opposite Jacquet comparison through Casselman's pairing, which
Lapid and Mínguez use in their non-integer case \(a < k + 1\) (manuscript p. 47). Adapted to
\(a = k + 1\), this comparison is the endpoint norm inequality of step 6. Kaplan, Lapid and Zou,
§7.1 (printed p. 1082), reduce the uniqueness of the reducibility point for Kazhdan–Patterson
covers to the argument of Lemma A.3, after Proposition 7.2.
