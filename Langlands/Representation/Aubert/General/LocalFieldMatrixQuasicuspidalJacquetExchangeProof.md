# Proof of the quasicuspidal reversed Jacquet formula for matrix Aubert duality

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixQuasicuspidalJacquetExchange`
has type `LocalFieldMatrixQuasicuspidalJacquetExchangeStatement.{u, v}`, with
no further hypotheses. [Statement](LocalFieldMatrixQuasicuspidalJacquetExchangeStatement.md)
It covers every field `F` with `LocalFieldData F`, of characteristic zero or
positive characteristic, every positive rank `n`, every witness `h`, every
block shape `C` and every finite-length smooth representation `A`. The carrier
universe of the representations is `max (u + 1) v`.

## Notation

As on the page of the module
[`LocalFieldMatrixJacquetRegrouping`](LocalFieldMatrixJacquetRegrouping.md),
`i_B`, `r_B`, `i_{B,S}` and `r_{B,S}` are the class maps of normalized
induction and Jacquet restriction along a block shape `B` and along a
refinement `S` of `B`, and
`D = Σ_B (-1)^(n - B.length) i_B ∘ r_B` is
`localFieldMatrixAlternatingOperator T n h`. The maps `i_B` and `r_B` are
built from the witness `h` of the statement.

Put `x = [A]`. Let `J` be the normalized Jacquet module of `A` along
`C.reverse`, the shape with the blocks of `C` in reverse order. The hypothesis
`IsLeviQuasicuspidal C.reverse J.representation` says that for every
refinement `S` of `C.reverse` whose refined parabolic subgroup
`refinedParabolic F C.reverse S` is not all of the Levi of `C.reverse`, the
coinvariants of `J` under `refinedUnipotent F C.reverse S` are a subsingleton.
Let `X` be the transport of `J` to the Levi of `C` along
`C.reversePermutation`, by `transportFunctor` and the conjugacy proof
`CuspidalSupport.conjugatesLevi_reversePermutation F C`. The statement asserts
`r_C(D x) = (-1)^(n - C.length) • [X]`.

For a refinement `Q` of `C`, write `t_Q` for
`localFieldCanonicalJacquetGeometricTerm T h C Q C.reversePermutation (hR C)`.
When some block shape `K` satisfies
`ConjugatesLevi K (C.flatten Q) C.reversePermutation`, this term is
`i_{C,Q} ∘ (flattenedLeviK0 F C Q)⁻¹ ∘ leviTransportK0 ∘ r_K`, and
`localFieldCanonicalJacquetGeometricTerm_eq` allows any such `K`.
`CuspidalSupport.MinimalRefinedJacquet.wholeRefinement C` is the refinement
that keeps every block of `C` whole.

## Argument

1. *Refinement witnesses.* The proof takes
   `hR = localFieldRefinedParabolicPreservation F T n`, which gives
   finite-length and exactness witnesses for the refined functors of every
   block shape.
2. *Regrouping.* `localFieldMatrixJacquet_reversalSum T h hn C hR`, evaluated
   at `x`, gives
   `r_C(D x) = Σ_Q (-1)^(refinementSignExponent C Q) • t_Q x`. By
   `Finset.sum_eq_single (wholeRefinement C)` it remains to show that
   `t_Q x = 0` for `Q ≠ wholeRefinement C` and to compute the term of the
   whole refinement.
3. *Proper refinements* (the private `reversalTerm_eq_zero`). Let
   `Q ≠ wholeRefinement C` and let `S = Geometric.outerReverseRefinement C Q`
   be the refinement of `C.reverse` that refines each block as `Q` refines the
   corresponding block of `C`.
   - `refinedParabolic F C.reverse S` is proper. Otherwise
     `Geometric.outerReverseLeviEquiv_mem_refinedParabolic_iff` puts every
     element of the Levi of `C` in `refinedParabolic F C Q`, and
     `Aubert.eq_wholeRefinement_of_refinedParabolic_eq_top` gives
     `Q = wholeRefinement C`.
   - The normalized refined Jacquet module of `J` along `S` has the
     coinvariants of `J` under `refinedUnipotent F C.reverse S` as carrier,
     which is a subsingleton by quasicuspidality. Its class is zero by
     `SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton`.
   - Restriction in stages, `localFieldIteratedJacquetMap_eq_flattened`,
     identifies `r_{C.reverse.flatten S} x` with the image of
     `r_{C.reverse,S}(r_{C.reverse} x)` under `flattenedLeviK0`. Hence
     `r_{C.reverse.flatten S} x = 0`.
   - `Geometric.conjugatesLevi_outerReverseFlattened` states that
     `C.reversePermutation` conjugates the Levi of `C.reverse.flatten S` onto
     that of `C.flatten Q`. With this source shape, the first factor of `t_Q`
     is `r_{C.reverse.flatten S}`, so `t_Q x = 0`.
4. *The whole refinement* (the private `reversalTerm_whole`): `t_W x = [X]`
   for `W = wholeRefinement C`.
   - Put `B = C.reverse`. The permutation `C.reversePermutation` is a minimal
     representative for `B` and `C`: its two order conditions are those of
     `Geometric.inverseReversalMinimal C`, which concerns the inverse
     permutation from `C` to `C.reverse`, with the two conditions exchanged.
   - `localFieldMatrixGeometricGrothendieck F T n hn B C` supplies
     intersection refinements `S'` of `B` and `R'` of `C` for this
     representative. The proof uses only these refinements and their
     intersection properties, not the class formula.
   - Since `C.reversePermutation` conjugates the whole Levi of `B` onto that
     of `C`, `CuspidalSupport.targetLevi_eq_top_of_conjugates` makes the
     target intersection the whole Levi of `C`. So
     `refinedLevi F C R' = ⊤`, and
     `CuspidalSupport.refinedParabolic_eq_top_of_refinedLevi_eq_top` with
     `eq_wholeRefinement_of_refinedParabolic_eq_top` gives `R' = W`.
   - `AllField.CuspidalSupport.associatedGeometricPieceEquivalence F T n`
     gives an equivalence between the geometric piece `P(J)` of `J` for
     `B`, `C`, this permutation, `S'` and `R'`, and the transport of `J`. Its
     hypotheses include quasicuspidality of `J`, association of the two Levis
     and minimality of the representative, which the proof supplies. The
     proof of that theorem uses none of these three: it uses the conjugacy
     and the intersection properties. `SmoothRep.mkIso` turns
     the equivalence into an isomorphism `P(J) ≅ X`. `X` has finite length by
     `CuspidalSupport.transportFunctor_preservesFiniteLength`, hence so has
     `P(J)`.
   - `localFieldFlattenedGeometricTerm_apply` gives `[P(J)] = t_{R'} x`, which
     is `t_W x`, and `ofObject_eq_of_iso` gives `[P(J)] = [X]`.
5. *Sign.* `Aubert.refinementSignExponent_wholeRefinement` gives
   `refinementSignExponent C W = n - C.length`, the number of simple roots of
   the Levi of `C`. Therefore `r_C(D x) = (-1)^(n - C.length) • [X]`.

## Source

The statement is a special case of Aubert, *Dualité dans le groupe de
Grothendieck de la catégorie des représentations lisses de longueur finie d'un
groupe réductif p-adique*, Trans. Amer. Math. Soc. 347 (1995), Theorem 1.7(2),
second formula `r_{L_J} ∘ D_G = Ad(w_J) ∘ D_{L_{J'}} ∘ r_{L_{J'}}` with
`J' = w_J⁻¹(J)`, printed p. 2181 (`aubert-1995-duality`), for `G = GL_n`. The
subset `J` of the simple roots corresponds to the block shape `C`, with
`|J| = n - C.length`, the subset `J'` to `C.reverse`, `w_J` to
`C.reversePermutation`, and `Ad(w_J)` to transport along
`conjugatesLevi_reversePermutation`. When `r_{L_{J'}}(A)` is quasicuspidal,
every term `i ∘ r` of `D_{L_{J'}}` for a proper subset of `J'` vanishes on it,
and the remaining term is the identity with sign
`(-1)^{|J'|} = (-1)^{n - C.length}`. This gives the statement.

Aubert's proof, printed pp. 2182–2183, expands `r_{L_J} ∘ D_G` with the
geometric lemma (1.3) and transitivity (1.1), regroups it in formula (1.9),
and shows that only `w = w_J` has a nonzero coefficient. With Aubert's
notation `L_K^w = w⁻¹ L_K w` (printed p. 2180), this gives
`r_{L_J} ∘ D_G = Ad(w_J) ∘ Σ_{K ⊂ J} (-1)^{|K|} i^{L_{J'}}_{L_K^{w_J}} ∘ r^G_{L_K^{w_J}}`.
For each `K ⊂ J`, the subgroup `L_K^{w_J} = w_J⁻¹ L_K w_J` is the standard
Levi subgroup `L_{w_J⁻¹(K)}` of `L_{J'}`. The term for `K` restricts from `G`
to this subgroup and induces from it to `L_{J'}`, and the outer `Ad(w_J)`
transports the resulting class from `L_{J'}` to `L_J`. Since `w_J⁻¹` maps the
subsets of `J` bijectively onto the subsets of `J'`, preserving cardinality,
transitivity of restriction once more gives `D_{L_{J'}} ∘ r_{L_{J'}}`.

The module `LocalFieldMatrixJacquetRegrouping` carries out the corresponding
calculation, indexed by the refinements `Q` of `C`, with the transport kept
between restriction and induction (step 2). The Lean proof does not form the
operator on the Levi of `C.reverse`. It applies quasicuspidality to each term
directly: a term for a proper refinement restricts along a flattened shape
that factors through a proper refined Jacquet module of the Jacquet module `J`
of the Notation section (step 3), and the term for the whole refinement is the
transport `X` (step 4).

## Dependencies

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Its representation-theoretic inputs are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixJacquet_reversalSum`, `localFieldCanonicalJacquetGeometricTerm_eq`, `localFieldFlattenedGeometricTerm_apply` | `LocalFieldMatrixJacquetRegrouping` | regrouped sum and its terms (steps 2–4) |
| `localFieldRefinedParabolicPreservation` | `LocalFieldRefinedParabolicPreservationProof` | refinement witnesses (step 1) |
| `localFieldMatrixGeometricGrothendieck` | `LocalFieldMatrixGeometricGrothendieckProof` | intersection refinements (step 4) |
| `localFieldIteratedJacquetMap_eq_flattened` | `LocalFieldMatrixInvolutivityProof` | restriction in stages (step 3) |
| `AllField.CuspidalSupport.associatedGeometricPieceEquivalence` | `Langlands.AllField.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof` | the whole piece is the transport (step 4) |
| `CuspidalSupport.targetLevi_eq_top_of_conjugates`, `CuspidalSupport.refinedParabolic_eq_top_of_refinedLevi_eq_top` | `Langlands.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof` | whole target intersection (step 4) |
| `Geometric.outerReverseRefinement`, `Geometric.outerReverseLeviEquiv_mem_refinedParabolic_iff` | `Langlands.Representation.Geometric.OuterReversal` | reversed refinement is proper (step 3) |
| `Geometric.conjugatesLevi_outerReverseFlattened` | `Langlands.Representation.Geometric.OuterReversalInduction` | source shape of a proper term (step 3) |
| `Geometric.inverseReversalMinimal` | `Langlands.Representation.Geometric.LeadingOppositeFiltration` | minimality of the reversal (step 4) |
| `Aubert.eq_wholeRefinement_of_refinedParabolic_eq_top`, `Aubert.refinementSignExponent_wholeRefinement` | `Langlands.Representation.Aubert.QuasicuspidalEigenvalue` | whole refinement and sign (steps 3–5) |
| `SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton` | `Langlands.Representation.Smooth.IrreducibleGrothendieckProof` | zero class of a zero module (step 3) |

The modules in the first four rows are under
`Langlands.Representation.Aubert.General`. The first row is the module
`LocalFieldMatrixJacquetRegrouping`, whose page lists its own inputs.

### Transitive dependencies

The traversal was computed at Library commit
`be365dd70f1f96fa2af1c43696f5ca70998bb4ae`, by the method of the
[GL rational comparison inventory](../../../../notes/aubert/gl-rational-comparison-dependencies.md).
Starting from a root, every reached constant of a module under `Langlands` was
expanded through `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers types
and values. A classification-module constant is one whose defining module lies
under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`. The counts include
auxiliary constants generated by Lean, such as `_proof_` lemmas.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldMatrixQuasicuspidalJacquetExchange` | 5,762 | 577 | 72 | 61 | 15 |
| `LocalFieldMatrixQuasicuspidalJacquetExchangeStatement` | 385 | 44 | 2 | 2 | 1 |
| `localFieldMatrixParabolicPreservation` | 5,301 | 522 | 67 | 56 | 13 |
| `localFieldRefinedParabolicPreservation` | 5,385 | 533 | 67 | 56 | 13 |
| `localFieldMatrixGeometricGrothendieck` | 5,335 | 527 | 67 | 56 | 13 |
| `localFieldMatrixQuasicuspidalJacquetExchange`, not expanding the three roots above | 1,068 | 115 | 8 | 8 | 4 |

The three roots `localFieldMatrixParabolicPreservation`,
`localFieldRefinedParabolicPreservation` and
`localFieldMatrixGeometricGrothendieck` reach the same 67 classification-module
constants, listed on [the page of the first](LocalFieldMatrixParabolicPreservationProof.md).
The 72 constants of the theorem are these 67 and five more:

- the four lemmas `blockIndex_flatten_index`,
  `blockIndex_flatten_index_eq_iff`, `blockIndex_eq_flatten` and
  `blockWeyl_flatten_le` of `Langlands.ProductLeviMinimalIndex` (module
  `Langlands.Representation.Classification.ProductLeviMinimalIndex`). They
  relate block indices of a shape and of its flattened refinements, and are
  exactly the classification-module constants reached by
  `Geometric.jacquetRefinementSignedSum_eq`;
- `Langlands.OppositeCuspidalJacquetFiltration.reversePermutation_symm_index_strictMono`
  (module `Langlands.Representation.Classification.OppositeCuspidalJacquetFiltrationProof`),
  which states that the inverse of the block reversal preserves the order
  inside each block. It is reached through `inverseReversalMinimal`, and
  among the declarations of this module only `reversalTerm_whole` and the
  theorem reach it.

The 15 classification modules are the 13 of the three roots together with
`ProductLeviMinimalIndex` and `OppositeCuspidalJacquetFiltrationProof`.

The statement reaches only
`Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff` and
`Langlands.FiniteLengthAssembly.length_comp_surjective`, in
`Langlands.Representation.Classification.FiniteLengthProof`, through
`transportFunctor_preservesFiniteLength`. They transfer finite length along a
surjective group homomorphism. The eight constants of the last row are the
five constants above, these two lemmas and
`Langlands.GeneralLinear.BlockShape.determinant_eq_one_of_mem_unipotentSubgroup`
(module `Langlands.Representation.Classification.SupercuspidalTwist`), which
states that unipotent matrices have determinant one. None of the eight states
a classification result.

Among the declarations of this module, `reversalTerm_eq_zero` reaches 706
project constants and three classification-module constants: the two
finite-length transfer lemmas and `determinant_eq_one_of_mem_unipotentSubgroup`.
`reversalTerm_whole` reaches 5,458 project constants and 68
classification-module constants: the 67 of the three roots and
`reversePermutation_symm_index_strictMono`. The following declarations used by
the proof, directly or through `LocalFieldMatrixJacquetRegrouping`, reach no
classification-module constant:
`AllField.CuspidalSupport.associatedGeometricPieceEquivalence`,
`ofRepresentation_eq_zero_of_subsingleton`, `conjugatesLevi_reversePermutation`,
`conjugatesLevi_outerReverseFlattened`,
`outerReverseLeviEquiv_mem_refinedParabolic_iff`,
`eq_wholeRefinement_of_refinedParabolic_eq_top`,
`refinementSignExponent_wholeRefinement` and
`Geometric.pointwiseJacquetCoefficientStatement`.

Further declarations reached by the traversal from the theorem:
`AllField.Geometric.padicGeometricLemma`,
`AllField.Classification.irreducibleProductFiniteLength`,
`AllField.Classification.normalizedInductionFiniteLength`,
`AllField.CuspidalSupport.padicLeviAdmissibleFactorization` and
`SmoothRep.filtrationGrothendieckStatement` (all under `Langlands`). The
traversal does not reach `localFieldMatrixInductionCommutation`,
`localFieldMatrixInvolutivity`, `localFieldIteratedInductionMap_eq_flattened`,
the `p`-adic `Langlands.Geometric.padicGeometricLemma`,
`AllFieldBZ.Geometric.padicGeometricLemma`,
`Langlands.Classification.irreducibleProductFiniteLength`,
`AllFieldBZ.Classification.irreducibleProductFiniteLength`,
`Aubert.LocalFieldGraded.inductionRing`,
`Aubert.LocalFieldGraded.localFieldGradedCommutativity`,
`LocalField.gelfandKazhdanContragredient`,
`SmoothRep.irreducibleGrothendieckStatement`,
`Aubert.refinementAlternatingSum_eq`,
`AllField.FiniteLengthAssembly.singleBlockJacquetInclusion`, or any constant
of `Langlands.Representation.LanglandsClassification`.
