# Proof of induction commutation for the matrix Aubert operator

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixInductionCommutation`
has type `LocalFieldMatrixInductionCommutationStatement.{u, v}`, with no further
hypotheses. [Statement](LocalFieldMatrixInductionCommutationStatement.md)
It covers every field `F` with `LocalFieldData F`, of characteristic zero or
positive characteristic, every rank `n`, including `n = 0`, and every block
shape `B` of `n`. The carrier universe of the representations is
`max (u + 1) v`.

## Notation

For a block shape `C` of `n` and a refinement `Q` of `B`,
`SmoothRep.FiniteLengthGrothendieckGroup.map` turns the normalized functors
into integer-linear maps of exact finite-length Grothendieck groups:

- `i_C` and `r_C` from normalized parabolic induction and normalized Jacquet
  restriction along `C`, between the Levi of `C` and `GL_n(F)`;
- `i_{B,Q}` and `r_{B,Q}` from normalized refined induction and normalized
  refined Jacquet restriction, between `refinedLevi F B Q` and the Levi of `B`.

With these maps, `localFieldMatrixAlternatingOperator` is
`D_G = Σ_C (-1)^(n - C.length) i_C ∘ r_C` and
`localFieldMatrixRefinedAlternatingOperator` is
`D_B = Σ_Q (-1)^(refinementSignExponent B Q) i_{B,Q} ∘ r_{B,Q}`. The theorem
asserts `D_G ∘ i_B = i_B ∘ D_B`.

## Witnesses

The exactness and finite-length witness `h` for all block shapes of `n` is
`localFieldMatrixParabolicPreservation F T n`. The witness `hR` for the
refinements of `B` is `localFieldRefinedParabolicPreservation F T n B Q`, one
refinement `Q` at a time. The proof then treats `n = 0` and `n > 0` separately,
because the geometric class formula used for `n > 0` assumes positive rank.

## Positive rank

Both sides are integer-linear maps out of the exact Grothendieck group of the
Levi of `B`. By `SmoothRep.FiniteLengthGrothendieckGroup.hom_ext_object` it
suffices to compare them on the class `x = [A]` of a finite-length smooth
representation `A` of that Levi.

1. *Geometric class formula.* For each block shape `C`,
   `localFieldMatrixGeometricGrothendieck` gives refinements `S_C w` of `B` and
   `R_C w` of `C` for each minimal representative `w`, with
   `sourceLevi F B C w = refinedLevi F B (S_C w)` and
   `sourceLevi F C B w⁻¹ = refinedLevi F C (R_C w)`. It also gives an
   enumeration `e_C : Fin m_C ≃ MinimalRepresentatives B C` and, for `A`, the
   equality `r_C (i_B x) = Σ_j [P_j A]`. Here `P_j` is the smooth geometric
   piece `AllField.CuspidalSupport.geometricPieceSmoothFunctor` for the
   representative `e_C j`. The proof chooses these data once for every `C`
   (`choose`).
2. *Factorization of a piece.* `localFieldGeometricPieceClass_eq_refined`
   states `[P A] = i_{C,R}(t(r_{B,S}[A]))`. Here `t` is
   `Geometric.refinedIntersectionTransportK0`, the K0 map of equality
   relabeling, inverse intersection conjugation by `w` and equality
   relabeling. The geometric piece functor is by definition refined Jacquet
   restriction along `S`, then this transport, then refined induction along
   `R`. The three maps are evaluated on the literal objects by
   `map_ofRepresentation` and
   `Geometric.refinedIntersectionTransportK0_finiteLengthClass`, and the two
   sides then agree definitionally.
3. *Induction in stages.* `localFieldIteratedInductionMap_eq_flattened`
   proves `i_B ∘ i_{B,Q} = i_{B.flatten Q} ∘ Geometric.flattenedLeviK0 F B Q`,
   where `flattenedLeviK0` is pullback along the continuous flattened-Levi
   isomorphism `flattenedLeviEquivContinuous`. On an object, the private
   `iteratedInductionClass_eq_flattened` composes two equivalences:
   `iteratedInductionEquivComposed`, from the iterated induction to the
   composed induction, and `composedInductionEquivFlattened`, from that to
   normalized induction along `B.flatten Q` of the pulled-back representation.
   `ofRepresentation_eq_of_equiv` turns the composite into an equality of
   classes, and `Geometric.flattenedLeviK0_finiteLengthClass` evaluates
   `flattenedLeviK0`.
4. *Weyl invariance on K0.* The private `inductionMap_eq_conjugated` proves
   `i_B = i_C ∘ CuspidalSupport.leviTransportK0 F B C w hw` whenever the
   permutation matrix of `w` conjugates the Levi of `B` onto that of `C`
   (`ConjugatesLevi`). On an object this is `localFieldMatrixInducedWeyl`, and
   `CuspidalSupport.leviTransportK0_finiteLengthClass` evaluates the transport.
5. *Transported pieces.* `localFieldTransportedInductionClass_eq_source`
   proves `i_C(i_{C,R}(t y)) = i_B(i_{B,S} y)` for every virtual class `y`.
   `Geometric.conjugatesLevi_flattened_intersections` shows that `w`
   conjugates the Levi of `B.flatten S` onto that of `C.flatten R`. The proof
   chains four equalities: step 3 for `(C, R)`; the identity
   `Geometric.flattenedLeviK0_comp_refinedIntersectionTransportK0`, which
   identifies the middle transport in flattened coordinates with whole-Levi
   transport; step 4 for the two flattened shapes; and step 3 for `(B, S)`.
6. *Regrouping.* Put `f Q = i_B(i_{B,Q}(r_{B,Q} x))` for a refinement `Q` of
   `B`. Steps 1, 2 and 5 give
   `i_C(r_C(i_B x)) = Σ_j f(S_C(e_C j))`, which `Fintype.sum_equiv` reindexes
   as a sum over `MinimalRepresentatives B C`. Hence `D_G(i_B x)` is
   `Geometric.refinementSignedSum B S f`, the sum over `C` with sign
   `(-1)^(n - C.length)` and over the minimal representatives `w` of
   `f(S_C w)`. `Geometric.refinementSignedSum_eq_refinement_sum`, with the
   source-Levi equalities of step 1, rewrites it as
   `Σ_Q (-1)^(refinementSignExponent B Q) f Q`. Its proof applies
   `refinementSolomonCoefficient_eq`: the signed number of minimal
   representatives whose source refinement is `Q` is the sign of `Q`. Since
   `i_B` is additive, this sum is `i_B(D_B x)`.

## Rank zero

`GL_0(F)` is trivial, and so is the Levi of every block shape of `0`. The
private `rankZeroBlockShape_eq` shows that `0` has a unique block shape, with
no blocks, so `n - C.length = 0`. A shape without blocks has a unique
refinement, and by `refinementSignExponent_eq` its sign exponent is
`0 - Σ_i (S i).length = 0`.

The private `trivialInductionCoinvariantEquiv` treats two trivial groups `G`
and `H`, a representation `ρ` of `H` on `V`, a subgroup `N` of `H` and a subgroup
`P` of `G`. It identifies the smooth induction to `G` of any representation of
`P` on the coinvariants of `ρ` by `N` with any representation `τ` of `G` on
`V`. The subgroup `P` is all of `G`, so `Induction.smoothInducedTopEquiv`
(evaluation at the identity) identifies the induced representation with the
trivial representation on the coinvariants. Since `N` is trivial,
`Jacquet.lift` of the identity is a linear isomorphism from the coinvariants to
`V`, with inverse `Jacquet.mk`. Every group element is the identity, so the
composite intertwines.

It gives `i_B ∘ r_B = id` on the Grothendieck group of `GL_0(F)` (private
`ambientInductionJacquet_rankZero`) and `i_{B,Q} ∘ r_{B,Q} = id` on that of
the Levi of `B` (private `refinedInductionJacquet_rankZero`).
Therefore `localFieldMatrixAlternatingOperator_rankZero` and the private
`refinedAlternatingOperator_rankZero` show that both operators are the identity
in rank zero. Both sides of the theorem are then `i_B`.

## Source

The statement is Aubert, *Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique*, Trans. Amer. Math. Soc. 347 (1995), Definition 1.5 and
Theorem 1.7(2), first equality, printed p. 2181 (`aubert-1995-duality`), for
`G = GL_n` and the standard Levi of `B`. A subset `I` of the simple roots
corresponds to a block shape `C`, with `|I| = n - C.length`, and a subset `K`
of `J` corresponds to a refinement of `B`.

The Lean proof follows Aubert's proof, printed pp. 2181–2182. Aubert expands
`D_G ∘ i_{L_J}` with the geometric lemma (1.3), uses transitivity of induction
(1.1) and Weyl invariance of induction (1.2), and obtains (1.8). He then
groups the terms by the Levi `L_K = L_J ∩ L_I^w`, counting the `w` of
`𝒟(I, J)` with a given `K`, and evaluates the signed count with Solomon's
identity. Steps 1 and 2 above are (1.3), step 3 is (1.1), step 4 is (1.2),
and step 6 is the grouping and Solomon's identity, here
`refinementSolomonCoefficient_eq`. Aubert cites (1.2) from Bernstein,
Deligne and Kazhdan; the Library's proof of `localFieldMatrixInducedWeyl`
takes a different route, described on
[its page](LocalFieldMatrixInducedWeylProof.md). Rank zero is a separate
case here because `localFieldMatrixGeometricGrothendieck` assumes `0 < n`.

## Dependencies

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Its representation-theoretic inputs are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixParabolicPreservation` | `LocalFieldMatrixParabolicPreservationProof` | witness `h` for all block shapes |
| `localFieldRefinedParabolicPreservation` | `LocalFieldRefinedParabolicPreservationProof` | witness `hR`, and the refined witnesses of every `C` |
| `iteratedInductionEquivComposed`, `composedInductionEquivFlattened` | `LocalFieldRefinedParabolicPreservationProof` | induction in stages (step 3) |
| `localFieldMatrixGeometricGrothendieck` | `LocalFieldMatrixGeometricGrothendieckProof` | geometric class formula (step 1) |
| `localFieldMatrixInducedWeyl` | `LocalFieldMatrixInducedWeylProof` | Weyl invariance of induced classes (step 4) |

The remaining inputs are K0 transports and finite-sum identities, with modules
under `Langlands.Representation`:
`Geometric.refinedIntersectionTransportK0` and
`Geometric.flattenedLeviK0_comp_refinedIntersectionTransportK0`
(`Geometric.InducedPieceGrothendieck`), `Geometric.flattenedLeviK0`
(`Geometric.FlattenedGrothendieckTransport`),
`CuspidalSupport.leviTransportK0` (`CuspidalSupport.LeviGrothendieckTransport`),
`Geometric.conjugatesLevi_flattened_intersections`
(`Geometric.FlattenedIntersectionTransport`),
`Geometric.refinementSignedSum_eq_refinement_sum`
(`Geometric.RefinementSolomonRegrouping`) and `Induction.smoothInducedTopEquiv`
(`Induction.SingleBlock`). The module `Geometric.InducedPieceGrothendieck` also
contains analogous composite identities for `p`-adic fields,
`normalizedInductionK0_comp_geometricPieceK0` and
`geometricPieceK0_eq_refinedInduction_comp_transport`. This proof does not
use them. It proves the local-field versions in steps 2 to 5.

### Transitive dependencies

The traversal was computed at Library commit
`e85e36c7b9615ffc5c2bbf2c69bb6db093b34fd3`, by the method of the
[GL rational comparison inventory](../../../../notes/aubert/gl-rational-comparison-dependencies.md).
Starting from a root, every reached constant of a module under `Langlands` was
expanded through `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers types
and values. A classification-module constant is one whose defining module lies
under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldMatrixInductionCommutation` | 7,979 | 846 | 129 | 107 | 22 |
| `LocalFieldMatrixInductionCommutationStatement` | 415 | 38 | 0 | 0 | 0 |
| `localFieldMatrixInducedWeyl` | 7,668 | 823 | 125 | 103 | 21 |
| `localFieldMatrixParabolicPreservation` | 5,301 | 522 | 67 | 56 | 13 |
| `localFieldRefinedParabolicPreservation` | 5,385 | 533 | 67 | 56 | 13 |
| `localFieldMatrixGeometricGrothendieck` | 5,335 | 527 | 67 | 56 | 13 |

The statement reaches no classification module. The 129 constants of the
theorem are the disjoint union of two sets:

- the 125 constants reached by `localFieldMatrixInducedWeyl`, distributed
  over its 21 modules with the counts listed on
  [its page](LocalFieldMatrixInducedWeylProof.md). The last three rows of the
  table reach the same 67 constants, all among these 125;
- four lemmas of `Langlands.Representation.Classification.ProductLeviMinimalIndex`,
  reached through `Geometric.refinementSignedSum_eq_refinement_sum`:
  `Langlands.ProductLeviMinimalIndex.blockIndex_flatten_index`,
  `blockIndex_flatten_index_eq_iff`, `blockIndex_eq_flatten` and
  `blockWeyl_flatten_le`. They are statements about block indices and Weyl
  groups of flattened block shapes, and involve no representation.

Without `localFieldMatrixInducedWeyl`, the traversal from the theorem reaches
71 classification-module constants, the 67 of the preservation theorems and
the four lemmas above. It then does not reach
`Langlands.Aubert.LocalFieldGraded.inductionRing`. The constituent
commutativity of the graded induction ring therefore enters only through the
Weyl theorem.

Among the declarations of this module, the rank-zero ones reach no
classification-module constant. `localFieldGeometricPieceClass_eq_refined`
reaches two, the finite-length transfer lemmas
`Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff` and
`Langlands.FiniteLengthAssembly.length_comp_surjective`.
`localFieldIteratedInductionMap_eq_flattened` reaches these two and
`Langlands.GeneralLinear.BlockShape.determinant_eq_one_of_mem_unipotentSubgroup`.
All three are among the 67. `localFieldTransportedInductionClass_eq_source`
reaches the 125 of the Weyl theorem.

Further reached declarations: `AllField.Geometric.padicGeometricLemma`,
`AllFieldBZ.Geometric.padicGeometricLemma`,
`AllField.Classification.irreducibleProductFiniteLength`,
`AllField.Classification.normalizedInductionFiniteLength`,
`AllFieldBZ.Classification.irreducibleProductFiniteLength`,
`Aubert.LocalFieldGraded.localFieldGradedCommutativity`,
`AllField.CuspidalSupport.padicLeviAdmissibleFactorization`,
`LocalField.gelfandKazhdanContragredient`,
`SmoothRep.filtrationGrothendieckStatement` and
`SmoothRep.irreducibleGrothendieckStatement` (all under `Langlands`). The
traversal does not reach the `p`-adic `Langlands.Geometric.padicGeometricLemma`,
`Langlands.Classification.irreducibleProductFiniteLength`,
`Langlands.Classification.normalizedInductionFiniteLength` or
`Langlands.CuspidalSupport.padicLeviAdmissibleFactorization`, and no constant
of `Langlands.Representation.LanglandsClassification`.
