# Proof of involutivity of the unadjusted matrix Aubert operator

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixInvolutivity`
has type `LocalFieldMatrixInvolutivityStatement.{u, v}`, with no further
hypotheses. [Statement](LocalFieldMatrixInvolutivityStatement.md)
It covers every field `F` with `LocalFieldData F`, of characteristic zero or
positive characteristic, and every rank `n`, including `n = 0`. The carrier
universe of the representations is `max (u + 1) v`.

## Notation

For a block shape `C` of `n` and a refinement `S` of a block shape `B`,
`SmoothRep.FiniteLengthGrothendieckGroup.map` turns the normalized functors
into integer-linear maps of exact finite-length Grothendieck groups:

- `i_C` and `r_C` from normalized parabolic induction and normalized Jacquet
  restriction along `C`, between the Levi of `C` and `GL_n(F)`;
- `i_{B,S}` and `r_{B,S}` from normalized refined induction and normalized
  refined Jacquet restriction, between `refinedLevi F B S` and the Levi of `B`.

With these maps, `localFieldMatrixAlternatingOperator` is
`D = Σ_C (-1)^(n - C.length) i_C ∘ r_C`, and
`localFieldMatrixRefinedAlternatingOperator` is
`D_B = Σ_S (-1)^(refinementSignExponent B S) i_{B,S} ∘ r_{B,S}` on the
Grothendieck group of the Levi of `B`. The flattened shape `B.flatten S`
concatenates the blocks of all `S i`. Its number of blocks is, by definition,
`Σ_i (S i).length`.

## Witness

The statement asks for a finite-length and exactness witness `h` for the
normalized induction and Jacquet functors of every block shape of `n`. The
proof takes `h = localFieldMatrixParabolicPreservation F T n` and then treats
`n = 0` and `n > 0` separately. The positive-rank part, the private
`matrixInvolutivity_positive`, holds for an arbitrary witness `h`.

## Rank zero

`localFieldMatrixAlternatingOperator_rankZero` states that in rank zero the
operator is the identity, for every witness. The square is then
`id ∘ id = id`.

## Positive rank

Fix a class `x` in the exact Grothendieck group of `GL_n(F)` and put
`f C = i_C(r_C x)` for each block shape `C` of `n`. Then
`D x = Σ_C (-1)^(n - C.length) f C`.

1. *Induction commutation.* For each block shape `B`,
   `localFieldMatrixInductionCommutation` gives a witness for the block shapes
   of `n`, a witness `hR_B` for the refinements of `B`, and the identity
   `D ∘ i_B = i_B ∘ D_B`. The proof chooses these data for all `B` at once
   (`choose`). The witnesses are proofs of propositions, so the operator and
   `i_B` built from the chosen witness agree definitionally with those built
   from `h`. Additivity of `D` gives
   `D(D x) = Σ_B (-1)^(n - B.length) i_B(D_B(r_B x))`.
2. *Expanding the inner operator.* Unfolding `D_B` and using additivity of
   `i_B` gives the double sum
   `Σ_B Σ_S (-1)^(n - B.length) (-1)^(refinementSignExponent B S) i_B(i_{B,S}(r_{B,S}(r_B x)))`.
   `refinementSignExponent_eq` rewrites the second exponent as
   `n - Σ_i (S i).length`, which is `n - (B.flatten S).length`.
3. *Nested terms are flattened terms.* The private
   `nestedInductionJacquet_apply` proves
   `i_B(i_{B,S}(r_{B,S}(r_B x))) = f(B.flatten S)`. Let `c` be
   `Geometric.flattenedLeviK0 F B S`, pullback along the continuous
   flattened-Levi isomorphism
   `flattenedLeviEquivContinuous F B S : (B.flatten S).Levi F ≃ₜ* refinedLevi F B S`.
   Two identities combine:
   - induction in stages, `localFieldIteratedInductionMap_eq_flattened`
     (from the module `LocalFieldMatrixInductionCommutationProof`):
     `i_B ∘ i_{B,S} = i_{B.flatten S} ∘ c`;
   - restriction in stages, `localFieldIteratedJacquetMap_eq_flattened`
     (this module): `c ∘ r_{B,S} ∘ r_B = r_{B.flatten S}`. By
     `SmoothRep.FiniteLengthGrothendieckGroup.hom_ext_object` it suffices to
     check this on the class of a finite-length smooth representation `A` of
     `GL_n(F)`. Let `Q` be the iterated normalized Jacquet module of `A`, first
     along `B`, then along `S`. `map_ofRepresentation` evaluates both sides on
     objects, and `Geometric.flattenedLeviK0_finiteLengthClass` evaluates `c`
     as the class of the pullback `V` of `Q`. Here `V` has finite length by
     `pullbackFunctor_preservesFiniteLength`. The private
     `flattenedJacquetIso` gives an isomorphism from the normalized Jacquet
     module of `A` along `B.flatten S` to `V`. It is
     `AllField.Parabolic.localFieldFlattenedJacquetEquivalence`, an equivariant
     linear equivalence between the two quotients, turned into an isomorphism of
     smooth representations by `SmoothRep.mkIso`. Isomorphic objects have
     equal classes (`ofObject_eq_of_iso`).
4. *Boolean cancellation.* After steps 2 and 3 the double sum is
   `Aubert.refinementAlternatingSum f`, the sum over `B` and `S` of
   `(-1)^(n - B.length) (-1)^(n - (B.flatten S).length) f(B.flatten S)`.
   `Aubert.refinementAlternatingSum_eq` identifies it with `f B₀`, where
   `B₀ = (BlockShape.cutEquiv n).symm ∅` is the shape without interior cuts.
   Its proof identifies the refinements of `B` with the shapes whose cut set
   contains that of `B` (`refinementCutsEquiv`) and exchanges the two sums.
   The coefficient of `f C` is then a signed sum over the subsets of the cuts
   of `C`, which vanishes unless `C` has no cuts, by Mathlib's
   `Finset.sum_powerset_neg_one_pow_card`. For `C = B₀` the coefficient is
   one.
5. *The one-block term.* `B₀` has no cuts, so `B₀.length - 1 = 0` by
   `BlockShape.cuts_card`. Since `0 < n`, the associated composition of `n` has
   positive length (`Composition.length_pos_iff`), and that length is
   `B₀.length`. Hence `B₀.length = 1`. The private `matrixWholeTerm` proves
   `i_B ∘ r_B = id` for every one-block shape `B`. By `hom_ext_object`,
   `map_ofRepresentation` and `ofObject_eq_of_iso`, it suffices to give, for
   every smooth representation `A` of `GL_n(F)` on a space `W`, an isomorphism
   from the normalized induction of the normalized Jacquet module of `A` to
   `A`. The private `oneBlockInductionJacquetIso` assembles it:
   - `AllField.FiniteLengthAssembly.singleBlockJacquetInclusion` is the
     quotient map from `W` to the Jacquet module, which intertwines the action
     through the Levi embedding with the normalized Jacquet action, since the
     half modulus of a one-block shape is trivial. It is injective
     (`singleBlockJacquetInclusion_injective`, from
     `BlockShape.jacquetMk_injective_of_length_le_one`: the unipotent radical of
     a one-block shape is trivial) and surjective
     (`BlockShape.jacquetMk_surjective`), hence a linear equivalence;
   - `BlockShape.singleBlockLeviEquiv` identifies the Levi of a one-block shape
     with `GL_n(F)`, through the Levi embedding. Transporting along it turns the
     inverse of the linear equivalence above into an equivalence between the
     Jacquet module, as a representation of `GL_n(F)`, and `A`;
   - `LocalFieldData.singleBlockNormalizedInducedEquiv` identifies normalized
     induction from a one-block shape with the transported Levi action, by
     evaluation at the identity (`Induction.smoothInducedTopEquiv`), since the
     parabolic subgroup is all of `GL_n(F)` and the half modulus is trivial.

   Therefore `f B₀ = x`, and `D(D x) = x`.

## Source

The statement is Aubert, *Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique*, Trans. Amer. Math. Soc. 347 (1995), Definition 1.5 and
Theorem 1.7(3), printed p. 2181 (`aubert-1995-duality`), for `G = GL_n`. A
subset `I` of the simple roots corresponds to a block shape `C`, with
`|I| = n - C.length`, and a subset `K` of `I` corresponds to a refinement `S`
of `C`, with `|K| = refinementSignExponent C S = n - (C.flatten S).length`. The whole set of simple roots
corresponds to the shape with one block, whose Levi is `GL_n(F)`.

The Lean proof follows Aubert's proof of (3), printed p. 2183. Aubert writes
`D_G ∘ D_G` as the alternating sum of the terms `D_G ∘ i_{L_I} ∘ r_{L_I}`,
replaces each by `i_{L_I} ∘ D_{L_I} ∘ r_{L_I}` with assertion (2), expands
`D_{L_I}`, and composes induction and restriction in stages with (1.1). The
coefficient of `i_{L_K} ∘ r_{L_K}` is then an alternating sum over the
subsets `I` of the simple roots containing `K`, which vanishes unless `K` is
the whole set. The remaining term is the identity. Step 1 above is
assertion (2), step 3 is (1.1), and step 4 is the vanishing of the
alternating sums. For `K` the whole set, Aubert's functors are induction
and restriction from `G` to itself, which are the identity. Step 5 proves that
the Library's normalized functors along the one-block shape compose to the
identity on classes. Rank zero, where `GL_0(F)` is the trivial group, is a
separate case of the Lean proof.

## Dependencies

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Its representation-theoretic inputs are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixParabolicPreservation` | `LocalFieldMatrixParabolicPreservationProof` | witness `h` |
| `localFieldMatrixInductionCommutation` | `LocalFieldMatrixInductionCommutationProof` | `D ∘ i_B = i_B ∘ D_B` and the witnesses `hR_B` (step 1) |
| `localFieldIteratedInductionMap_eq_flattened` | `LocalFieldMatrixInductionCommutationProof` | induction in stages (step 3) |
| `localFieldMatrixAlternatingOperator_rankZero` | `LocalFieldMatrixInductionCommutationProof` | rank zero |
| `AllField.Parabolic.localFieldFlattenedJacquetEquivalence` | `Langlands.Representation.Parabolic.LocalFieldFlattenedJacquetEquivalenceProof` | restriction in stages (step 3) |
| `Aubert.refinementAlternatingSum_eq` | `Langlands.Representation.Aubert.RefinementCancellation` | cancellation (step 4) |
| `AllField.FiniteLengthAssembly.singleBlockJacquetInclusion`, `singleBlockJacquetInclusion_injective` | `Langlands.AllField.Representation.Classification.FiniteLengthProof` | one-block Jacquet module (step 5) |
| `LocalFieldData.singleBlockNormalizedInducedEquiv` | `Langlands.AllField.Representation.Induction.SingleBlockSupplement` | one-block induction (step 5) |

The modules in the first four rows are under
`Langlands.Representation.Aubert.General`. The K0 transport
`Geometric.flattenedLeviK0` and its evaluation
`Geometric.flattenedLeviK0_finiteLengthClass` are in
`Langlands.Representation.Geometric.FlattenedGrothendieckTransport`.

### Transitive dependencies

The traversal was computed at Library commit
`eab853d077ce9b9ee1b398332f8ddb9f461f2e47`, by the method of the
[GL rational comparison inventory](../../../../notes/aubert/gl-rational-comparison-dependencies.md).
Starting from a root, every reached constant of a module under `Langlands` was
expanded through `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers types
and values. A classification-module constant is one whose defining module lies
under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`. The counts include
auxiliary constants generated by Lean, such as `_proof_` and `_simp_` lemmas.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldMatrixInvolutivity` | 8,043 | 856 | 136 | 113 | 22 |
| `LocalFieldMatrixInvolutivityStatement` | 301 | 31 | 0 | 0 | 0 |
| `localFieldMatrixInductionCommutation` | 7,979 | 846 | 129 | 107 | 22 |
| `localFieldMatrixParabolicPreservation` | 5,301 | 522 | 67 | 56 | 13 |
| `localFieldMatrixInvolutivity`, not expanding `localFieldMatrixInductionCommutation` | 5,544 | 545 | 78 | 66 | 14 |
| `localFieldMatrixInvolutivity`, not expanding `localFieldMatrixInductionCommutation`, `localFieldMatrixParabolicPreservation` or `localFieldRefinedParabolicPreservation` | 940 | 89 | 14 | 13 | 4 |

The statement reaches no classification module. The 136 constants of the
theorem are the disjoint union of three sets:

- the 129 constants reached by `localFieldMatrixInductionCommutation`, listed
  on [its page](LocalFieldMatrixInductionCommutationProof.md). The 67 constants
  of `localFieldMatrixParabolicPreservation` are among them;
- five constants of `Langlands.AllField.Representation.Classification.FiniteLengthProof`:
  `singleBlockJacquetInclusion`, its three auxiliary proof constants and
  `singleBlockJacquetInclusion_injective`. They state that the Jacquet
  quotient map of a one-block shape is an injective intertwining map, and use
  no classification theorem;
- `Langlands.ProductLeviMinimalIndex.blockIndex_flatten_index_ne` (in
  `Langlands.Representation.Classification.ProductLeviMinimalIndex`) and one
  auxiliary simp lemma, reached through `refinementCutsEquiv`. They state that
  coordinates in different coarse blocks lie in different blocks of a
  flattened shape.

The 14 constants of the last row are these seven, the two finite-length
transfer lemmas `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff`
and `Langlands.FiniteLengthAssembly.length_comp_surjective`,
`Langlands.GeneralLinear.BlockShape.determinant_eq_one_of_mem_unipotentSubgroup`,
and the four block-index lemmas `blockIndex_flatten_index`,
`blockIndex_flatten_index_eq_iff`, `blockIndex_eq_flatten` and
`blockWeyl_flatten_le` of `ProductLeviMinimalIndex`. They concern block
indices, finite length along surjective group homomorphisms, determinants of
unipotent matrices and one-block Jacquet modules; none of them states a
classification result. The six `ProductLeviMinimalIndex` constants are
exactly those reached by `refinementAlternatingSum_eq`.

Among the declarations of this module, `oneBlockInductionJacquetIso` and
`matrixWholeTerm` reach only the five `singleBlockJacquetInclusion`
constants. `flattenedJacquetIso` reaches only
`determinant_eq_one_of_mem_unipotentSubgroup`, which is also the only one
reached by `localFieldFlattenedJacquetEquivalence`.
`localFieldIteratedJacquetMap_eq_flattened` and
`nestedInductionJacquet_apply` reach that lemma and the two finite-length
transfer lemmas.

Further declarations reached by the traversal from the theorem:
`AllField.Geometric.padicGeometricLemma`,
`AllFieldBZ.Geometric.padicGeometricLemma`,
`AllField.Classification.irreducibleProductFiniteLength`,
`AllField.Classification.normalizedInductionFiniteLength`,
`AllFieldBZ.Classification.irreducibleProductFiniteLength`,
`Aubert.LocalFieldGraded.inductionRing`,
`Aubert.LocalFieldGraded.localFieldGradedCommutativity`,
`AllField.CuspidalSupport.padicLeviAdmissibleFactorization`,
`AllFieldBZ.CuspidalSupport.padicLeviAdmissibleFactorization`,
`LocalField.gelfandKazhdanContragredient`,
`SmoothRep.filtrationGrothendieckStatement` and
`SmoothRep.irreducibleGrothendieckStatement` (all under `Langlands`). The
traversal does not reach the `p`-adic `Langlands.Geometric.padicGeometricLemma`,
`Langlands.Classification.irreducibleProductFiniteLength`,
`Langlands.Classification.normalizedInductionFiniteLength` or
`Langlands.CuspidalSupport.padicLeviAdmissibleFactorization`, and no constant
of `Langlands.Representation.LanglandsClassification`.
