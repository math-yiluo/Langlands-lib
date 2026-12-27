# Opposite induction on fixed Weyl cells

`FixedWeyl.Cover` is a geometric condition on the opposite inducing chart
and the standard parabolics for stable faces. It asks for ordered double
cosets with the fixed cells indexed by the fixed minimal representatives
of the ordinary Weyl group. At the longest representative the specified
group representative is $1$. Elsewhere the representative and the
`CellData.AtFace` conditions come from a common datum indexed by the Weyl
element and the retained intersection subset.

`Nested` requires the parabolic and its radical at each lifted Levi face
to be preimages under the standard chart and the corresponding Levi to
lie in the opposite parabolic. The other hypotheses of `models_of_cover`
include the equivariant root indexing, opposed charts with a splitting,
closed parabolics with compact quotients, continuous projections, radicals
that are limits of compact subgroups, exact terminal data, and a realization
of the ambient input by induction from the opposite chart.

For the nonlongest representatives the proof uses `CellData.exists_models`
to select one model that works for all occurrences. For a longest cell
`longest_mem` forces the face to contain the associated cut. Thus it is
`face` of a stable Levi face. The retained subset recovers this face by
`image_face` and `unlabel_label`. The identity representative and `Nested`
allow `Opposed.atLongest` to provide the geometric datum. On the model
obtained by induction in stages, the operator on values is the given
outside action of the inducing representation, by `source_identity` and
`models_longestData`. The empty face in `recover` only provides a default
for unused labels. These models give the required orbit filtrations by
`models_of_orbitMatches` and `Support.orbitFiltration`.

`trace_of_cover` applies `trace_of_models` with the Levi `LabelTerms`, a
standard induction realization of the target from the assigned dual, a
full terminal realization and the connected comparison. Take Haar measures
$\mu$ and $\nu$ on the ambient and Levi identity subgroups, respectively.
`LabelTerms` identifies $\nu$ with the restriction of the full Levi Haar
measure. The transfer of tests in `trace_of_models` also requires that
$\nu$ be right invariant.

The resulting trace identity includes the ambient center correction.
This is an internal step for the single-piece comparison of AGIKMS,
Appendix B, §§B.2–B.5.
The construction assumes the specified geometry, including the indexing
of the double cosets in `Cover`.
