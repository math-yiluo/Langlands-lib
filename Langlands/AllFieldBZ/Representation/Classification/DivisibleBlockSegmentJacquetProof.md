# Jacquet restriction in divisible segment blocks

`Langlands.AllFieldBZ.Classification.divisibleBlockSegmentJacquet`
proves `DivisibleBlockSegmentJacquetStatement.{uF,uV} F T` for every
nonarchimedean local field package \(F\) and topological data \(T\).
The socle formula orders the contiguous subsegments from the
beginning of the segment. The special head formula orders them
from the end, using the same ordered sizes of the Levi blocks.

`divisibleBlockSegmentJacquet_of_full` uses the ambient endpoint as
an irreducible socle in both orders. The special head has this
realization in the decreasing product by the opposite-endpoints
theorem. Choose the corresponding endpoint of each subsegment.
`nonempty_segmentInduced_iso_subsegments` and
`productInduction_map_injective` embed the induced product of
these endpoints into the ambient ordered segment induction.

The induced product of the endpoints is nonzero by
`nontrivial_normalizedProduct`. The ambient product has finite
length, so `exists_mem_range_of_isIrreducibleSocle` places its socle
inside the image of the embedded product. Lifting the socle
embedding gives a nonzero map to the product. Evaluation at the
identity, through `exists_ne_zero_normalizedJacquet_hom`, gives a
nonzero map from the normalized Jacquet module to the external
tensor of the endpoints. Admissibility from `cuspidalEmbedding`
and the admissible Schur lemma give scalar endomorphisms of each
factor. The external tensor is irreducible, so the map is surjective.

The full equal-block formulas identify the uniform Jacquet modules
with irreducible tensors of the original supercuspidal twists.
`glCuspidalTensor` also gives quasicuspidality of the ordered
inducing tensor. These facts allow `jacquet_map_injective` to
apply the nonassociation criterion and unique uniform refinement.
The resulting bijective intertwiner gives the equivariant
equivalence in the statement, with the subsegment degrees
transported to the actual block sizes.

The unconditional theorem supplies `segmentSocleExistence`,
`segmentHeadExistence`, `segmentOppositeEndpoints`, and
`segmentFullJacquet` to the reduction.

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  Propositions 3.4 and 9.5, printed pp. 181–182 and 198, give the
  two-block formulas in the two orders.
  [Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
  Section 2.3(a)–(c), printed p. 446, gives exactness, evaluation
  adjunction, and transitivity of the normalized functors.
  [Bernstein–Zelevinsky (1977)](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)
