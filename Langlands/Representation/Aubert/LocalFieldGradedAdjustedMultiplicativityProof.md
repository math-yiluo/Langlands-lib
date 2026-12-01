# Proof of unital multiplicativity of the graded adjusted Aubert operator

`Langlands.Aubert.LocalFieldGraded.localFieldGradedAdjustedMultiplicativity`
has type `LocalFieldGradedAdjustedMultiplicativityStatement.{u, v}`, with no
further hypotheses. [Statement](LocalFieldGradedAdjustedMultiplicativityStatement.md)
It covers every field `F` with `LocalFieldData F`, of characteristic zero or
positive characteristic. It holds on the whole graded group
`GradedGrothendieckGroup T`, the direct sum over all natural ranks,
including rank zero, of the exact finite-length Grothendieck groups of
smooth complex representations of \(\mathrm{GL}_n(F)\) at carrier universe
`max (u + 1) v`.

## Witnesses

Given `F` and `T`, the proof forms the package
`K := AllFieldBZ.LocalFieldPackage.ofField F`. Then `K.TopologicalData` is
`LocalFieldData K.Carrier`, so `T` is used unchanged. The witnesses of the
statement are

- `hx := localFieldBinaryProductExactLength`, finite length and exactness
  in each variable of the binary normalized induction product in all ranks;
- `h := localFieldMatrixParabolicPreservation F T`, finite length and
  exactness of normalized parabolic induction and normalized Jacquet
  restriction along every block shape of every rank.

With them, `m := multiplication T hx`, `one := unit T`, the class in rank
zero of the trivial line `unitObject T`, and
`d := gradedAdjustedOperator T h`. The theorem proves `d one = one` and
`d (m x y) = m (d x) (d y)` for all graded classes `x` and `y`.

## The unadjusted graded operator

Write `D_n` for `localFieldMatrixAlternatingOperator T n (h n)`, the signed
sum of normalized induction–Jacquet terms of Aubert's Definition 1.5. The
private `gradedUnadjustedOperator T h` is the direct sum of the maps
`inclusion T n ∘ D_n`. Call it `U`. The private `gradedUnadjusted_inclusion`
evaluates it on a homogeneous class: `U (inclusion T n x) = inclusion T n (D_n x)`.

*Unit.* The private `gradedUnadjusted_unit` proves `U one = one`. By
definition `one` is `inclusion T 0` of a class, and
`localFieldMatrixAlternatingOperator_rankZero` says that `D_0` is the
identity.

*Homogeneous products.* The private `gradedUnadjusted_multiplication_inclusion`
proves `U (m (inclusion T a x) (inclusion T b y)) = m (U (inclusion T a x)) (U (inclusion T b y))`
for exact classes `x` of rank `a` and `y` of rank `b`.

- If `a = 0`, `inclusion_zero_eq_smul` gives an integer `k` with
  `k • unit T = inclusion T 0 x`: every exact class of the trivial group
  \(\mathrm{GL}_0(F)\) is an integer multiple of the trivial line. Linearity,
  `gradedUnadjusted_unit` and the left unit law `multiplication_unit_left`
  make both sides equal to `k • U (inclusion T b y)`.
- If `b = 0`, the same argument uses `multiplication_unit_right`.
- If `a, b > 0`, `multiplication_homogeneous` rewrites the product as
  `inclusion T (a + b) (binaryProduct T hx a b x y)`, and the identity is
  `localFieldMatrixAlternating_binaryProduct_positive`, applied after
  `gradedUnadjusted_inclusion`.

*All classes.* The private `gradedUnadjusted_multiplication` extends the
identity `U (m x y) = m (U x) (U y)` to all graded classes. It applies
`DirectSum.linearMap_ext` first to the maps `U ∘ (m.flip y)` and
`(m.flip (U y)) ∘ U` of `x`, and then, for homogeneous `x`, to the maps
`U ∘ m x` and `m (U x) ∘ U` of `y`.

## Positive ranks

`localFieldMatrixAlternating_binaryProduct_positive` is proved in
`Langlands.Representation.Aubert.General.LocalFieldBinaryRefinedAlternating`.
[Its page](General/LocalFieldBinaryRefinedAlternating.md) gives the
argument. The map `localFieldBinaryLeviTensorMap` sends a tensor of
classes of `GL_a(F)` and `GL_b(F)` to the class of the external tensor
product on the Levi of the binary shape. Normalized induction of that class
is the graded product (`localFieldBinaryLeviTensorMap_induced`). The
refined Jacquet and induction tensor theorems show that the refined
alternating operator of the binary Levi acts on such a tensor as the tensor
of `D_a` and `D_b`, because the signs split over the two blocks.
`localFieldMatrixInductionCommutation` moves `D_(a+b)` past normalized
induction.

## From the unadjusted to the adjusted operator

`localFieldSupportSignLaws K T hx` gives the four clauses of
`LocalFieldSupportSignLawsStatement` for the sign maps
`sign n := adjustOperator T n LinearMap.id`. On an irreducible class of rank
`n` whose supercuspidal support has `k` members, `sign n` multiplies by
\((-1)^{n-k}\). Let `S` be the direct sum of the maps
`inclusion T n ∘ sign n`. The proof uses three of the clauses:

- `adjustOperator T n D = D ∘ sign n` for every endomorphism `D` of the
  rank-`n` group;
- `S (m x y) = m (S x) (S y)`;
- `S one = one`.

The second clause, `sign n ∘ sign n = id`, is not used.

The first clause gives `d = U ∘ S`. By `DirectSum.linearMap_ext` it suffices
to compare the two maps on `inclusion T n x`. There
`gradedAdjustedOperator_homogeneous` gives
`inclusion T n (adjustOperator T n D_n x)`. The first clause rewrites this
as `inclusion T n (D_n (sign n x))`, which `gradedUnadjusted_inclusion`
identifies with `U (S (inclusion T n x))`.

Hence `d one = U (S one) = U one = one`, and

`d (m x y) = U (S (m x y)) = U (m (S x) (S y)) = m (U (S x)) (U (S y)) = m (d x) (d y)`.

## Source

Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d'un groupe réductif p-adique*,
Trans. Amer. Math. Soc. 347 (1995) (`aubert-1995-duality`). Section 2
(printed pp. 2183–2184) sets \(G_n = \mathrm{GL}_n(F)\) for \(n > 0\) and
\(G_0 = \{e\}\), and forms \(\mathcal R = \bigoplus_n \mathcal R(G_n)\) with
Zelevinsky's product. Just before Definition 2.1 (printed p. 2184) Aubert
notes that \(D_{G_{\alpha_1+\alpha_2}}(\pi_1 \times \pi_2)\) is the
induction of \(D_{G_{\alpha_1}}(\pi_1) \otimes D_{G_{\alpha_2}}(\pi_2)\),
by Theorem 1.7 and Definition 1.5. Definition 2.1 then sets
\(D(\pi) = (-1)^{|I|} D_{G_n}(\pi)\) for irreducible
\(\pi \in \mathscr E(I)\). The proof of Theorem 2.3 (printed p. 2185) uses
that `D` is an endomorphism of the ring \(\mathcal R\). Aubert does not
spell out how this property follows from the multiplicativity of the
\(D_{G_n}\) and from the behaviour of the sign on products. The Lean proof
proves it from these two facts:

- the multiplicativity of the unadjusted operators in positive ranks is
  `localFieldMatrixAlternating_binaryProduct_positive`. It uses
  `localFieldMatrixInductionCommutation` for Theorem 1.7(2), printed
  p. 2181;
- the multiplicativity of the sign is the third clause of the support-sign
  laws. Their proof shows that every irreducible subquotient of a product
  of irreducible representations with supports `s` and `t` has support
  `s + t`. Hence \(|I|\) is additive for the irreducible constituents of a
  product;
- rank zero, which Aubert's argument leaves implicit, is treated here by
  `localFieldMatrixAlternatingOperator_rankZero`, `inclusion_zero_eq_smul`
  and the unit laws.

## Dependencies

Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound` for
the theorem. Its direct inputs are the following; all modules are under
`Langlands.Representation.Aubert`.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldBinaryProductExactLength` | `LocalFieldBinaryProductExactLengthProof` | witness `hx` |
| `localFieldMatrixParabolicPreservation` | `General.LocalFieldMatrixParabolicPreservationProof` | witness `h` |
| `localFieldMatrixAlternating_binaryProduct_positive` | `General.LocalFieldBinaryRefinedAlternating` | homogeneous products in positive ranks |
| `localFieldMatrixAlternatingOperator_rankZero` | `General.LocalFieldMatrixInductionCommutationProof` | `D_0` is the identity |
| `inclusion_zero_eq_smul` | `LocalFieldGradedAssociativeUnitProof` | rank-zero classes are multiples of `one` |
| `multiplication_unit_left`, `multiplication_unit_right` | `LocalFieldGradedInductionUnit` | unit laws |
| `multiplication_homogeneous` | `LocalFieldGradedGrothendieck` | product of homogeneous classes |
| `localFieldSupportSignLaws` | `LocalFieldSupportSignLawsProof` | `d = U ∘ S`, and `S` is multiplicative and unital |
| `gradedAdjustedOperator_homogeneous` | `LocalFieldGradedAdjustedOperator` | `d` on homogeneous classes |

### Transitive dependencies

The constants reached from the theorem were computed at Library commit
`eab853d077ce9b9ee1b398332f8ddb9f461f2e47`, by the method of the
[GL rational comparison inventory](../../../notes/aubert/gl-rational-comparison-dependencies.md).
Starting from a root, every reached constant of a module under `Langlands`
was expanded through `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers
types and values. A classification-module constant is one whose defining
module lies under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldGradedAdjustedMultiplicativity` | 8,316 | 888 | 157 | 118 | 29 |
| `LocalFieldGradedAdjustedMultiplicativityStatement` | 5,011 | 496 | 54 | 30 | 11 |
| `localFieldMatrixAlternating_binaryProduct_positive` | 8,173 | 857 | 130 | 108 | 22 |
| `localFieldMatrixInductionCommutation` | 7,979 | 846 | 129 | 107 | 22 |
| `localFieldSupportSignLaws` | 5,382 | 517 | 56 | 32 | 13 |

The 157 classification-module constants of the theorem are the union of
three sets:

- the 129 constants reached by `localFieldMatrixInductionCommutation`,
  described on [its page](General/LocalFieldMatrixInductionCommutationProof.md);
- the 56 constants reached by `localFieldSupportSignLaws`, described on
  [its page](LocalFieldSupportSignLawsProof.md). Twenty-nine of them are
  among the 129. The other 27 come from the supercuspidal support theory
  used for the signs. They are `Langlands.AllFieldBZ.glSupercuspidalEmbedding` and
  `Langlands.AllFieldBZ.glSupercuspidalSupportUniqueness` with their
  statements `GLSupercuspidalEmbeddingStatement` and
  `GLSupercuspidalSupportUniquenessStatement`, and seventeen constants of
  the namespace `Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData`:
  the structure `CuspidalDatum` with `CuspidalDatum.mk`, `.rec`, `.casesOn`,
  `.rank`, `.rank_pos`, `.cls` and `.IsRepresentedBy`;
  `IsCuspidalConstituent`, `IsCuspidalSubrepresentation` and
  `IsCuspidalSubrepresentation.isCuspidalConstituent`;
  `IsSupercuspidalSupport`; `cuspidalProductInduced`; `cuspidalShape` with
  its auxiliary proof `cuspidalShape._proof_1`; and
  `exists_cuspidalSubrepresentation_of_levi_equiv` and
  `exists_cuspidalSubrepresentation_of_product_embedding`. The remaining six
  are `Langlands.Classification.IsIrreducibleSubrepresentation`,
  `Langlands.GeneralLinear.SupercuspidalClass`,
  `Langlands.GeneralLinear.SupercuspidalRep.isoClass`,
  `Langlands.GeneralLinear.SupercuspidalRep.isoClass_eq_iff`,
  `Langlands.SmoothRep.IsSubquotient.of_iso_left` and
  `Langlands.SmoothRep.IsSubrepresentation.isSubquotient`;
- `Langlands.Classification.ProductLengthProof.selfMatching_of_finiteLength`,
  reached through `localFieldBinaryLeviTensorMap`, as described on the page
  of the positive-rank theorem.

The statement reaches 54 of the 56 constants of `localFieldSupportSignLaws`,
through `adjustOperator`. The other two,
`Langlands.AllFieldBZ.Classification.normalizedProduct_embedding_of_factor_embeddings`
and `Langlands.FiniteTensor.externalMap_injective`, are among the 129.
`localFieldBinaryProductExactLength` reaches 37 and
`localFieldMatrixParabolicPreservation` 67 classification-module constants,
all among the 129. `localFieldMatrixAlternatingOperator_rankZero`,
`inclusion_zero_eq_smul`, the two unit laws and `multiplication_homogeneous`
reach none.

The 29 classification modules are the 22 modules reached by
`localFieldMatrixInductionCommutation` and seven modules reached only
through the support signs: `Segments`, `SupercuspidalEmbeddingProof`,
`SupercuspidalEmbeddingTransport`, `SupercuspidalSupport`,
`SupercuspidalSupportStatement` and `SupercuspidalSupportUniquenessProof`
under `Langlands.AllFieldBZ.Representation.Classification`, and
`ConstituentRelations` under `Langlands.Representation.Classification`.

The traversal from the theorem reaches
`Langlands.AllFieldBZ.CuspidalSupport.productConstituentSupport`,
`Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength`,
`Langlands.AllField.Classification.irreducibleProductFiniteLength`,
`Langlands.AllField.Classification.normalizedInductionFiniteLength`,
`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixInducedWeyl`,
`Langlands.Aubert.LocalFieldGraded.localFieldGradedCommutativity`,
`Langlands.AllField.Geometric.padicGeometricLemma`,
`Langlands.AllFieldBZ.Geometric.padicGeometricLemma` and
`Langlands.LocalField.gelfandKazhdanContragredient`. It does not reach the
`p`-adic `Langlands.Classification.irreducibleProductFiniteLength`,
`Langlands.Classification.normalizedInductionFiniteLength`,
`Langlands.glSupercuspidalEmbedding`,
`Langlands.glSupercuspidalSupportUniqueness` or
`Langlands.Geometric.padicGeometricLemma`, and no constant of
`Langlands.Representation.LanglandsClassification`.
