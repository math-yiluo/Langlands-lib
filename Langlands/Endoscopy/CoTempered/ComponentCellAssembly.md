# Component trace comparison from stable cells

This internal reduction concerns the single-piece case of AGIKMS
Proposition B.3.2(2a) and the extension in §§B.4–B.5. It gives a
sufficient geometric criterion for `ComponentEuler.GeometricTerms`.
The latter is used in the argument comparing the assignment with
opposite normalized induction.

## Geometric input

`CellCover` asks for an ordered double-coset decomposition at each
stable target face. The fixed cells are indexed bijectively by the
indicated minimal representatives in the folded Coxeter system. The
entry in `X` for a representative and its relative subset must give
the actual representative of the cell and admit a `CellData.AtFace`
identification. This includes the stabilizer, projection and scalar
identities and compactness of the stabilizer quotient. The subset is
the simple image of the retained target subset intersected with the
retained inducing subset.

The separate longest-entry hypothesis specifies `InductionChart.longestData`
for each subset. Here the refined subgroup, source radical, point map
and character are the refinement for the corresponding source face, its
unipotent radical, the chart projection and the chart character pulled
back by that projection.

## Proof

`filtered_of_cells` assumes exact terminal data on both sides, a split
induction chart, the above geometry, an induced realization with its
outside action, the source coefficient and action identities, closedness
and compactness conditions. In particular the corrected outside action
for the longest representative has to equal the chosen source extension.

Term admissibility follows from degree admissibility. `CellData.exists_models`
supplies simultaneous pieces for the other representatives. At the
longest representative `models_longestData` uses `presented_longest`
with the operator on the specified source term. `CellCover.filtered`
applies `filteredTerms_of_orbitMatches` to these models, so no filtration
or pieces need be supplied separately.

`geometricTerms_of_cells` applies `geometricTerms_withLongest` when the
assigned target representation satisfies the induction chart comparison
on the coefficient. It takes Haar measures on the ambient and Levi identity
subgroups. The Levi measure is the restriction of the full Levi Haar
measure and is also assumed right invariant. This reduction
leaves the group-specific geometry, the choice of extension and the
stated representation hypotheses to the application.
