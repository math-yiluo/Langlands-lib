# Ordered transfer on the realized tests

`orderedRealization` proves `OrderedRealizationStatement`. It uses the
geometric operators for the three groups and the matching relation of
the given orbital atlas. Write `D` for its table and `R` for `D.row`.
The proof first obtains the identity with `R`, where the hypotheses
describe the orbital data, and then transfers the result to `D`.

## Comparison in row coordinates

Fix a representative and its ordered cuts `Y`. The group data
`MeasuredRows.charts` provide a matching chart and express each mixed
grid evaluation as a multiple of a regular orbital evaluation.
`leviCharts_of_measured` constructs the corresponding charts from the
measured Levi data. The reference chart satisfies `Generated` by
`generated_of_productTests`, using finite tensor expansion in the
rectangular case and polarization in the exchange case. The second part of
`orderedRegular` now gives `Y.GridSpan` for the group chart.

The proof of `OrderedCuts.geometry` uses `orderedMatching` with
`orderedOrbital` and `Transfer.matching` to identify group matching
and to obtain Levi matching. `orderedRestriction` gives measured
descent. For each cut `orderedPartition` supplies weight descent from
the partition of classes. `orderedWeights` deduces coset descent,
using strict orbits. Its level for the zero test supplies the radical
condition on the outer component. Applying `orderedCosets` with the
deep coset formula gives the orbital lifts and their compact averages.
Together these establish `TestGeometry`.

For each of the three families of cuts, `GeometricOperators.componentInduction` uses
`orderedConnected` in the connected case and `orderedOrthogonal` in
the full even orthogonal case. `TestGeometry.inputs` combines these
comparisons with the packet sign count and the support, descent,
lifting, image and deep translation results. This is where the
presentations, ordinary catalog, inner kinds and relabelling enter.
`OrderedCuts.endoscopicAubert` applies the signed Levi expansion to
these inputs. Substituting the assumed identifications of the transfer
and duality gives the row conclusion.

## Recovering the original normalization

The lemma `Transfers.endoscopicAubert_of_row` works for any transfer
table with the duality of a family of models. Fix the ambient group
`G`, the two ordered factors `H`, `J`, and let

\[
  z = \frac{\operatorname{correction}(G)}
           {\operatorname{correction}(H)\operatorname{correction}(J)} .
\]

All three corrections are nonzero. Row matching of an ambient test
with \((t_+,t_-)\) is exactly original matching with \((z t_+,t_-)\),
by linearity of the tensor in the first argument. Scaling commutes
with the transport of connected tests to a factor key. For both the
ordinary realization and the realization of the model duality at zero,
evaluation of \(v_+\) on \(z t_+\) equals evaluation of \(zv_+\) on
\(t_+\). The proof uses induction on the finitely supported vector and
linearity of the underlying distributions on each singleton.

Apply the row identity to \(v,zv_+,v_-\). Its premise follows from
the original transfer hypothesis by the first evaluation formula.
The second formula converts the conclusion back. Multiplication by
\(z\) is bijective on the first connected test space, so this proves the
claim for every original matching pair, with the same ambient test and
support. No test-linearity assumption on an arbitrary `Duality` is used.
