# Jacquet shuffle formula for two actual segment socles

`Langlands.AllFieldBZ.Classification.twoSegmentSocleShuffleJacquet` proves
`TwoSegmentSocleShuffleJacquetStatement.{uF,uV,uW} T` for a nonarchimedean
local field package `F` and its topological data `T`. The universes of the
field, the supercuspidal carriers, and the irreducible representations tested
for Jordan–Hölder multiplicity are independent.

The entry theorem supplies the published `segmentFullJacquet` to
`TwoSegmentShuffle.twoSegmentSocleShuffleJacquet`. The latter applies the
normalized geometric lemma to the two actual socles and deletes the zero
grades detected by indivisible source refinement sizes. When all the sizes
are divisible by the cuspidal rank, the flattened source Levi conjugates onto
the whole target Levi. Refined Jacquet restriction gives a tensor of the
increasing Jacquet tensors of the two segments, and inverse Weyl transport
puts those factors in the corresponding shuffle order.
[Filtration and counting](TwoSegmentShuffleAssembly.md), [geometric piece equivalence](TwoSegmentShufflePieces.md), [single-segment formula](SegmentFullJacquetProof.md)

The resulting filtration has one irreducible grade for each subset of target
positions occupied by the first segment. Its length is the binomial count of
those subsets. For a fixed irreducible target representation, each subset
whose tensor is equivalent to that representation contributes one to its
multiplicity, including when several subsets give equivalent tensors.

## Sources

- Bernstein and Zelevinsky (1977), `bernstein-zelevinsky-1977-induced-i`,
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`,
  §2.12, printed p. 448. [Original article](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)
- Zelevinsky (1980), `zelevinsky-1980-induced-ii`,
  SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`,
  §1.6, printed pp. 171–172, and §3.1, printed p. 180. [Original article](https://www.numdam.org/articles/10.24033/asens.1379/)
