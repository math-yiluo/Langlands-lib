# A common piece across the target parabolics

In the component trace argument for AGIKMS Appendix B one needs a single
piece for all occurrences of the same geometric term. This internal
criterion describes the input in terms of subgroups and characters.

`Support.CellData` fixes the representative, the refined parabolic, the
source radical, a homomorphism to the source group and a scalar character
on the refined parabolic. `CellData.AtFace` identifies a stable cell at a
target face with these data. It requires compactness of the stabilizer
quotient in the target Levi, the prescribed preimage and radical image,
triviality of the inducing character on that image, agreement of the
source points modulo the image, and the formula for the combined scalar.

`AtFace.agrees` compares two such identifications. Dividing their two
congruences gives the required congruence between source projections.
The inducing characters therefore agree. Cancelling them from the two
scalar formulas gives equality of the relative Haar factors.

`CellData.exists_models` assumes an induced realization with specified
outside action, a source description of the coefficient, the compact
subgroup condition on each target radical and admissibility of the
original terms. It gives one piece satisfying `CellData.Models` across
all fixed occurrences in ordered double-coset filtrations. The proof
selects any one occurrence, applies `StableCell.reference`, then transfers
the resulting presentation to the others by `Agrees.presented`. It
concludes with `StableCell.orbitMatch`. When there is no occurrence the
model condition is empty and the supplied default piece suffices.
