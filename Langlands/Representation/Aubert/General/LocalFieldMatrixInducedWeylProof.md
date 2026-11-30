# Proof of Weyl invariance of normalized matrix induction classes

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixInducedWeyl`
proves `LocalFieldMatrixInducedWeylStatement.{u, v}` with no further
hypotheses. [Statement](LocalFieldMatrixInducedWeylStatement.md)
The theorem covers every field `F` with `LocalFieldData F`, of characteristic
zero or positive characteristic, and every rank `n`, including `n = 0`. It
also covers all standard block shapes `B` and `C` of `n`, every permutation
`w` of `Fin n` whose permutation matrix conjugates the Levi of `B` onto that
of `C`, and every finite-length smooth complex representation `σ` of the
Levi of `B` at carrier universe `max (u + 1) v`. Let `I` be the normalized
induction of `σ` along `B` and `J` the normalized induction along `C` of its
transport by `w`. The theorem gives finite-length witnesses for `I` and `J`
and equality of their classes in the exact finite-length Grothendieck group
of `GL_n(F)`.

## Finite length

`localFieldMatrixParabolicPreservation` gives, for every block shape, that
normalized induction preserves finite length and short exact sequences of
finite-length objects. `CuspidalSupport.transportFunctor_preservesFiniteLength`
shows that the transport of `σ` along `w` has finite length. The first
clause of the preservation theorem for `B` and `C` then supplies the two
witnesses.

## Rank zero

For `n = 0` both shapes have no blocks, so `C = B`
(`GeneralLinear.BlockShape.ext_of_size`). The condition for `w` to lie in the
block Weyl group `Geometric.blockWeyl B` is vacuous on `Fin 0`.
`CuspidalSupport.transportWeylEquiv` then shows that transport along `w`
is equivalent to `σ`. The private `inducedClass_eq_of_equiv` passes an
equivalence of inducing representations through
`LocalFieldData.normalizedParabolicInducedEquiv` and
`ofRepresentation_eq_of_equiv`. This
gives equal classes for an arbitrary finite-length representation of the
trivial Levi.

## Positive rank: reduction to irreducible inputs

Let `n > 0`. `SmoothRep.FiniteLengthGrothendieckGroup.map` turns each
functor that preserves finite length and finite-length short exact sequences
into an integer-linear map of exact Grothendieck groups. The proof forms
three such maps:

- `l` from normalized induction along `B`;
- `r` from normalized induction along `C`;
- `tr` from transport along `w`, using
  `CuspidalSupport.transportFunctor_preservesFiniteLength` and
  `CuspidalSupport.transportFunctor_preservesShortExact`.

It proves `l = r ∘ tr` with `Langlands.Aubert.hom_ext_irreducible`. Two
integer-linear maps out of the exact finite-length Grothendieck group agree
once they agree on the classes of all irreducible representations. The
lemma uses the realization map `SmoothRep.realizeIrreducibles` from the free
abelian group on irreducible isomorphism classes and its surjectivity
(`SmoothRep.irreducibleGrothendieckStatement`). The reduction therefore
accounts for every short exact relation, including nonsplit extensions.
`map_ofRepresentation` evaluates the three maps on an object class.
Evaluating `l = r ∘ tr` at the class of `σ` gives the asserted equality.

## Irreducible inputs

The private `irreducible_classes` treats an irreducible `σ`.

1. *Factor the Weyl element.* `CuspidalSupport.minimalConjugatingCosets`
   writes `w = p * b`, where `p` is a minimal permutation conjugating the
   Levi of `B` onto that of `C` and `b` lies in `Geometric.blockWeyl B`.
   `CuspidalSupport.conjugatesLevi_of_blockIndex` shows that `b` conjugates the Levi of `B`
   to itself. `CuspidalSupport.exists_blockMap_of_conjugatesLevi` gives a
   permutation `e` of the blocks compatible with `p`. With minimality,
   `CuspidalSupport.eq_blockPermutation_of_blockIndex` gives
   `C = B.permute e` and `p = B.blockPermutation e`.
2. *Remove the internal part.* `CuspidalSupport.transportWeylEquiv` shows
   that transport along `b` is equivalent to `σ`. `CuspidalSupport.transportEquiv`
   carries this through transport along `p`, and
   `CuspidalSupport.transport_transport` identifies the composite transport
   with transport along `w = p * b`.
3. *Factor the inducing representation.*
   `AllField.CuspidalSupport.irreducibleLeviAdmissibility` shows that `σ` is
   admissible. `AllField.CuspidalSupport.padicLeviAdmissibleFactorization`
   then gives irreducible admissible representations `A i` of the blocks
   `GL_{B.size i}(F)`, in the same carrier universe, with `σ` equivalent to
   their external tensor `B.blockTensor`.
4. *Reorder the tensor.* `CuspidalSupport.blockPermutationTensorEquiv`
   identifies the transport of this tensor along `B.blockPermutation e` with
   the tensor along `B.permute e` of the reordered family `A (e i)`.
5. *Pass to products.* `LocalFieldData.normalizedParabolicInducedEquiv` transfers both
   equivalences to the induced representations. The normalized induction
   along `B` of `σ` is equivalent to the normalized product induction
   `normalizedProductInductionFunctor T B` of the family `A`, over the local
   field package `AllFieldBZ.LocalFieldPackage.ofField F`. The other
   induction is equivalent to the product along `B.permute e` of the family
   `A (e i)`. `FiniteLengthAssembly.finiteLength_of_injective` moves finite
   length to the two products along the inverse equivalences.
6. *Reorder the classes.* The private `ordered_classes_perm` uses the
   commutative ring `LocalFieldGraded.inductionRing`.
   `LocalFieldGraded.orderedProduct_class`, applied in both orders, writes
   the homogeneous class of each product as `∏ i, Z i` or `∏ i, Z (e i)`,
   where `Z i` is the homogeneous class of `A i`. Reindexing a product over
   the finite type `Fin B.length` (`Equiv.prod_comp`) requires the
   commutativity of the ring, which is
   `LocalFieldGraded.localFieldGradedCommutativity`. Taking the rank-`n`
   component (`DirectSum.component` and `DirectSum.component.lof_self`)
   recovers equality in the exact Grothendieck group of `GL_n(F)`.

## Sources

The statement is the matrix case of Ban and Jantzen, *The Langlands quotient
theorem for finite central extensions of p-adic groups II: intertwining
operators and duality* (2016), Proposition 4.1(3), printed p. 158
(`ban-jantzen-2016-duality`, SHA-256
`7885375b64f6146a16d2b7807447bb913e411bf73735877aca2d62f80dd4dac4`):
`i^G_M ∘ w = i^G_L` when `M = w L w⁻¹`. As they explain there, the
argument they extend relies on linear independence of characters, the
Langlands classification and the geometric lemma. The Lean proof takes a
different route. It replaces the Langlands classification by the
commutativity of the `GL_n` induction ring, following Zelevinsky,
*Induced representations of reductive p-adic groups II* (1980)
(`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`):

- the identification of irreducible representations of a block Levi with
  tensor products of irreducible block representations (§1.5, printed
  p. 171);
- the ring `R = ⊕ R(G_n)`, whose multiplication is given by the induction
  functors (§1.7, printed pp. 172–173);
- the notation `ρ₁ × ⋯ × ρ_r` for induction from the block Levi (§1.8,
  printed p. 174);
- commutativity of `R` (Theorem 1.9, printed p. 174).

## Classification-module dependencies

The transitive dependencies of `localFieldMatrixInducedWeyl` were computed at
Library commit `20200b7e8cbaed9d5318c8f709fc813e536a81d4`, by the method of
the [GL rational comparison inventory](../../../../notes/aubert/gl-rational-comparison-dependencies.md).
Starting from the theorem, every reached constant of a module under
`Langlands` was expanded through `Lean.ConstantInfo.getUsedConstantsAsSet`,
which covers types and values. A classification-module constant is one
whose defining module lies under one of
`Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`, whatever its namespace.
The diagnostic compiled with no errors or warnings. The theorem depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldMatrixInducedWeyl` | 7,668 | 822 | 125 | 103 | 21 |
| `LocalFieldMatrixInducedWeylStatement` | 249 | 23 | 0 | 0 | 0 |
| `LocalFieldGraded.orderedProduct_class` | 6,539 | 631 | 88 | 70 | 14 |

The statement alone reaches no classification module, so all 125 constants
enter through the proof. The declarations of this module and of
`LocalFieldOrderedProductClass` use the following other declarations whose
closures contain classification-module constants.

| Direct dependency | Classification-module constants in its closure |
| --- | ---: |
| `Langlands.Aubert.LocalFieldGraded.inductionRing` | 88 |
| `Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixParabolicPreservation` | 67 |
| `Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength` | 37 |
| `Langlands.Aubert.localFieldBinaryProductExactLength` | 37 |
| `Langlands.CuspidalSupport.transportFunctor_preservesFiniteLength` | 2 |
| `Langlands.AllField.CuspidalSupport.irreducibleLeviAdmissibility` | 1 |
| `Langlands.AllFieldBZ.Derivative.OrderedCuspidalProductNondegeneracy.headTailBridge` | 1 |
| `Langlands.FiniteLengthAssembly.finiteLength_of_injective` | 1 |
| `Langlands.SmoothRep.isIrreducible_universeLift_iff` | 1 |

The lemma `FiniteLengthAssembly.finiteLength_of_injective` is itself defined
in `Langlands.Representation.Classification.FiniteLengthProof`.

The 125 constants are the union of the 88 reached by `inductionRing` and the
67 reached by `localFieldMatrixParabolicPreservation`; 30 lie in both. Every
other row is contained in this union. The 37 constants reached by
`AllFieldBZ.Classification.irreducibleProductFiniteLength` are the same as
those reached by `localFieldBinaryProductExactLength`, and lie among the 88.
Of the 88, 86 are reached by `localFieldGradedCommutativity`. The other two,
`Langlands.Classification.BinaryProductBridge.binary_eq_twoBlocks` and
`Langlands.Classification.twoBlockFactors`, are reached through
`localFieldGradedAssociativeUnit`. The traversal counts the whole theorem
`localFieldMatrixParabolicPreservation`. Its statement also covers the
normalized Jacquet functor, so the closure contains the Jacquet
finite-length constants, although the proof here uses only the two
induction clauses.

All 125 constants are listed below by defining module, each by its full
declaration name. The third and fourth columns count those reached by
`inductionRing` and by `localFieldMatrixParabolicPreservation`. Of the 125,
43 are compiler-generated auxiliaries (`_proof_n`, `_simp_n_m` and
`match_n_m` constants). The table names the declaration each belongs to,
and an auxiliary listed as `x` after a declaration `D` is the compiled
constant `D.x`. Private declarations appear under their compiled names.

| Defining module | Constants | Via `inductionRing` | Via `localFieldMatrixParabolicPreservation` | Declarations reached |
| --- | ---: | ---: | ---: | --- |
| `Langlands.AllField.Representation.Classification.FiniteLengthProof` | 9 | 0 | 9 | `Langlands.AllField.FiniteLengthAssembly.finiteLength_normalizedJacquet_of_refinements`, `Langlands.AllField.FiniteLengthAssembly.finiteLength_of_refinedJacquet`, `Langlands.AllField.FiniteLengthAssembly.isAdmissible_levi_subrepresentation`, `Langlands.AllField.FiniteLengthAssembly.isAdmissible_normalizedJacquet`, `Langlands.AllField.FiniteLengthAssembly.normalizedJacquet_eq_twist`, `Langlands.AllField.FiniteLengthAssembly.refinedJacquetMap_surjective`, `Langlands.AllField.FiniteLengthAssembly.refinement_measure_lt` (with 1 auxiliary `_proof_1_1`), `Langlands.AllField.Parabolic.normalizedJacquetFiniteLength` |
| `Langlands.AllField.Representation.Classification.IrreducibleProductEmbedding` | 4 | 0 | 4 | `Langlands.AllField.Classification.irreducibleProductEmbedding`, `Langlands.AllField.Classification.irreducibleProduct_embedding`, `Langlands.AllField.Classification.irreducible_supercuspidalProduct_embedding`, `Langlands.AllField.Classification.normalizedProduct_embedding_of_factor_embeddings` |
| `Langlands.AllField.Representation.Classification.IrreducibleProductEmbeddingStatement` | 1 | 0 | 1 | `Langlands.AllField.Classification.IrreducibleProductEmbeddingTheorem` |
| `Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof` | 3 | 0 | 3 | `Langlands.AllField.Classification.irreducibleProductFiniteLength`, `_private.Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof.0.Langlands.AllField.Classification.flattenSupercuspidalFactors`, `_private.Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof.0.Langlands.AllField.Classification.flattenSupercuspidalFactors_obj` |
| `Langlands.AllField.Representation.Classification.NormalizedProductFiniteLengthProof` | 4 | 0 | 4 | `Langlands.AllField.Classification.ProductLengthProof.irreducibleLevi`, `Langlands.AllField.Classification.ProductLengthProof.leviPreservation`, `Langlands.AllField.Classification.ProductLengthProof.step`, `Langlands.AllField.Classification.normalizedInductionFiniteLength` |
| `Langlands.AllField.Representation.Classification.NormalizedProductFiniteLengthStatement` | 1 | 0 | 1 | `Langlands.AllField.Classification.IrreducibleProductFiniteLength` |
| `Langlands.AllFieldBZ.Representation.Classification.CuspidalProductContragredient` | 1 | 1 | 0 | `Langlands.AllFieldBZ.Classification.CuspidalProductContragredient.nonempty_contragredient_productEquiv` |
| `Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductEmbedding` | 4 | 4 | 0 | `Langlands.AllFieldBZ.Classification.irreducibleProductEmbedding`, `Langlands.AllFieldBZ.Classification.irreducibleProduct_embedding`, `Langlands.AllFieldBZ.Classification.irreducible_supercuspidalProduct_embedding`, `Langlands.AllFieldBZ.Classification.normalizedProduct_embedding_of_factor_embeddings` |
| `Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductEmbeddingStatement` | 1 | 1 | 0 | `Langlands.AllFieldBZ.Classification.IrreducibleProductEmbeddingTheorem` |
| `Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductFiniteLengthProof` | 3 | 3 | 0 | `Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength`, `_private.Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductFiniteLengthProof.0.Langlands.Classification.flattenSupercuspidalFactors`, `_private.Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductFiniteLengthProof.0.Langlands.Classification.flattenSupercuspidalFactors_obj` |
| `Langlands.AllFieldBZ.Representation.Classification.NormalizedProductFiniteLengthStatement` | 1 | 1 | 0 | `Langlands.AllFieldBZ.Classification.IrreducibleProductFiniteLength` |
| `Langlands.Representation.Classification.FiniteLengthProof` | 14 | 2 | 14 | `Langlands.FiniteLengthAssembly.complementaryProjection` (with 2 auxiliaries `_proof_1`, `_proof_2`), `Langlands.FiniteLengthAssembly.complementaryProjection_surjective`, `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff`, `Langlands.FiniteLengthAssembly.finiteLength_of_complement` (with 2 auxiliaries `_simp_1_2`, `_simp_1_3`), `Langlands.FiniteLengthAssembly.finiteLength_of_injective`, `Langlands.FiniteLengthAssembly.finiteLength_of_surjective`, `Langlands.FiniteLengthAssembly.finite_of_surjective`, `Langlands.FiniteLengthAssembly.finite_summand`, `Langlands.FiniteLengthAssembly.length_comp_surjective`, `Langlands.FiniteLengthAssembly.length_eq_add_of_complement` |
| `Langlands.Representation.Classification.IrreducibleProductEmbedding` | 1 | 1 | 1 | `Langlands.FiniteTensor.externalMap_injective` |
| `Langlands.Representation.Classification.NormalizedProductFiniteLengthProof` | 3 | 0 | 3 | `Langlands.Classification.ProductLengthProof.finiteLength_of_injective`, `Langlands.Classification.ProductLengthProof.finiteLength_of_range_eq_ker`, `Langlands.Classification.ProductLengthProof.finiteLength_of_surjective` |
| `Langlands.Representation.Classification.Supercuspidal` | 11 | 11 | 11 | `Langlands.GeneralLinear.BlockShape.conjugateUnipotent`, `Langlands.GeneralLinear.IsSupercuspidal`, `Langlands.GeneralLinear.SupercuspidalRep`, `Langlands.GeneralLinear.isSupercuspidal_of_equiv`, `Langlands.GeneralLinear.supercuspidalProperty`, `Langlands.Jacquet.coinvariantsEquiv` (with 4 auxiliaries `_proof_1` to `_proof_4`), `Langlands.Jacquet.coinvariants_subsingleton_iff` |
| `Langlands.Representation.Classification.SupercuspidalContragredientAux` | 13 | 13 | 10 | `Langlands.GeneralLinear.isSupercuspidal_iff_standard`, `Langlands.Jacquet.coinvariantsConjEquiv` (with 6 auxiliaries `_proof_1` to `_proof_6`), `Langlands.Jacquet.coinvariants_conj_subsingleton_iff`, `Langlands.eq_zero_of_smoothDual_annihilates`, `Langlands.isIrreducible_iff_of_equiv`, `Langlands.isIrreducible_of_smoothContragredient`, `Langlands.isIrreducible_smoothContragredient_iff_of_bidual` |
| `Langlands.Representation.Classification.SupercuspidalSupport` | 5 | 5 | 5 | `Langlands.SmoothRep.IsSubquotient.of_iso_right`, `Langlands.SmoothRep.hom_hom_injective`, `Langlands.SmoothRep.hom_hom_surjective`, `Langlands.SmoothRep.isSubquotient_iff_exists` (with 1 auxiliary `match_1_1`) |
| `Langlands.Representation.Classification.SupercuspidalTwist` | 1 | 1 | 1 | `Langlands.GeneralLinear.BlockShape.determinant_eq_one_of_mem_unipotentSubgroup` |
| `Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof` | 43 | 43 | 0 | `Langlands.Classification.TwoFactorCommutativity.annihilator` (with 4 auxiliaries `_proof_1` to `_proof_4`), `Langlands.Classification.TwoFactorCommutativity.annihilatorQuotientEquiv`, `Langlands.Classification.TwoFactorCommutativity.annihilatorRestrict` (with 11 auxiliaries `_proof_1` to `_proof_11`), `Langlands.Classification.TwoFactorCommutativity.annihilatorRestrict_eq_zero_iff`, `Langlands.Classification.TwoFactorCommutativity.annihilatorRestrict_surjective`, `Langlands.Classification.TwoFactorCommutativity.annihilator_antitone`, `Langlands.Classification.TwoFactorCommutativity.annihilator_bot`, `Langlands.Classification.TwoFactorCommutativity.annihilator_top`, `Langlands.Classification.TwoFactorCommutativity.dualSeries` (with 4 auxiliaries `_proof_1` to `_proof_4`), `Langlands.Classification.TwoFactorCommutativity.dualSeries_graded`, `Langlands.Classification.TwoFactorCommutativity.haveSameJordanHolderFactors_of_comp`, `Langlands.Classification.TwoFactorCommutativity.isSmooth_quotientRep`, `Langlands.Classification.TwoFactorCommutativity.isSmooth_toRepresentation`, `Langlands.Classification.TwoFactorCommutativity.quotientProjection` (with 1 auxiliary `_proof_1`), `Langlands.Classification.TwoFactorCommutativity.quotientRepEquiv` (with 5 auxiliaries `_proof_1` to `_proof_5`), `Langlands.Classification.TwoFactorCommutativity.subrepInclusion` (with 2 auxiliaries `_proof_1`, `_proof_2`) |
| `Langlands.Representation.Classification.TwoSupercuspidalBinaryProductBridge` | 1 | 1 | 0 | `Langlands.Classification.BinaryProductBridge.binary_eq_twoBlocks` |
| `Langlands.Representation.Classification.TwoSupercuspidalProductStructureStatement` | 1 | 1 | 0 | `Langlands.Classification.twoBlockFactors` |

The classification inputs therefore fall into three groups.

- *Finite length of products of irreducibles.* Two all-field ports of the
  `p`-adic finite-length theorem for normalized products of irreducibles
  are reached: `Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength`,
  over `AllFieldBZ.LocalFieldPackage`, and
  `Langlands.AllField.Classification.irreducibleProductFiniteLength`, over
  `LocalFieldData F`, together with
  `Langlands.AllField.Classification.normalizedInductionFiniteLength`. Their
  proofs reach supercuspidal embeddings and the regrouping of supercuspidal
  factors.
- *Finite length of normalized Jacquet modules.* This group consists of
  `Langlands.AllField.Parabolic.normalizedJacquetFiniteLength` and its
  helpers.
- *Constituent commutativity.* The commutativity of `inductionRing` uses the
  smooth-dual comparison for normalized products, together with the
  dual-filtration and transport lemmas of the two-factor constituent
  argument.

The remaining constants concern supercuspidality and contragredients,
subquotients, block shapes, tensors and general finite-length algebra. No constant of
`Langlands.Representation.LanglandsClassification` is reached, and none of the
21 modules is a segment or multisegment classification module. Outside the
classification trees, the closure contains
`Langlands.LocalField.gelfandKazhdanContragredient`,
`Langlands.AllFieldBZ.Parabolic.productDualReversal` and
`Langlands.AllFieldBZ.CuspidalSupport.cuspidalEmbedding`. It does not
contain the `p`-adic `Langlands.Classification.irreducibleProductFiniteLength`
or `Langlands.Classification.normalizedInductionFiniteLength`.
