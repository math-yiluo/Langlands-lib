# The two standard characters on the mixed Jacquet table with component-tempered input

In the mixed step of AGIKMS §7.6, pp. 132–137, the argument with a smaller parameter uses the selected inducing member and a summand on the ambient group. `MixedComponentTableAssemblyStatement` connects the Jacquet calculations for these members to `MixedComponentTableModel.Data`.

First, if the inverse of a permutation of the disjoint union acts on every group by the given duality, that duality is surjective on each group. This part requires only the action hypothesis.

For the second part, fix a Jacquet table, a family with degree parity, and a positive induction operator $I$. Use `MixedComponentSelectionTable.System`, its original `Segment` and `Diagrams`, the previous-length law, case (4c), the self-duality of the original labels and the common standard family on the inducing group. `Rows` gives the inverse relations for the two group maps, the ambient swap and derivative inputs, the label and component comparisons at the new generators and the ambient standard character for $I$. It asks for segment data for the enlarged parameter off the line or below the initial length. At a mark on the line at or above the upper length it asks for `Line`, including the full induction operators, branching bounds, pair identities, evenness, commutation and the split comparison at coincident endpoints. All these data precede selection.

Assuming the selection-table, bounded, projection, positive, replacement, endpoint-row and Jacquet ambient statements, there is a single selection input giving `MixedComponentTableModel.Data` for every selection on that input. Both standard characters use induction restricted on the input to the same family. This is a conditional comparison. It neither supplies the local representation data nor asserts that a selection exists without the selection theorem.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
