# Adjacent linked-pair reduction for segment products

The local step in Zelevinsky's §6.7 sends an irreducible embedding into a
product with an adjacent preceding pair to an embedding into one of two
products. The first transposes the pair. The second replaces it with the
union followed by the intersection when nonempty.

`linkedSegmentSocleEmbeddingReduction_of_gluing` takes the two-step
filtration of the forward pair from `LinkedSegmentSocleGluingStatement`.
`AdjacentSegmentSwapLifting.regroup_direct` combines the two adjacent
blocks into one while retaining all other factors. The two-factor
filtration then gives a filtration of the full normalized product by
`Parabolic.productSlotFiltration`. Transport the original embedding through
the regrouping isomorphism and apply
`ObjectRepFiltration.exists_injective_graded` to obtain an embedding into a
graded piece.

For the grade isomorphic to the union–intersection product,
`Parabolic.exists_injective_productSlotFiltration_graded` gives an embedding
into the induced product with that replacement in the combined block.
`SegmentProductDatum.nonempty_concatenate_induced_iso` identifies this
product with the induction of the concatenated datum.
`concatenate_replacementFiber_segments` gives the required list equality
with the original prefix and suffix, and `replacementFiber_socles` supplies
the socle condition for each inner block before concatenation. For the
other grade, the same filtration map lifts its injection into the reversed
pair to the larger product. `AdjacentSegmentSwapLifting.regroup_swapped`
then identifies that product with the adjacent transposition of the
original datum.

`linkedSegmentSocleEmbeddingReduction` supplies the forward filtration by
`linkedSegmentSocleGluing`. It proves
`LinkedSegmentSocleEmbeddingReductionStatement` for every local field
package and its topological data.

The source is A. V. Zelevinsky, *Induced representations of reductive
\(p\)-adic groups II. On irreducible representations of \(\mathrm{GL}(n)\)*
(1980), §6.7, printed p. 190. The retained source ID is
`zelevinsky-1980-induced-ii` and its SHA-256 is
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`. [Original article](https://www.numdam.org/articles/10.24033/asens.1379/)
