# From lower conclusions to the restricted comparison

`criticalStep` first applies `CriticalDegreeStatement` to the standard row, assembly and tests. At each strictly smaller index it extracts the full relations, unitary membership and spectral conclusion from `Below`. The smaller residual group is supplied by `CriticalDegree.smaller`. For each ordered factor `CriticalDegree.ordered` converts positivity of the opposite degree to strict descent, and provides both descents for a noncentral component.

The proof applies `Sources` with precisely this lower information and the degree and test data. It proves `Reads` by commuting both localization squares, replacing the two lifted classes by the common index, and using the index and localization laws of `Coordinates` on the given sign representative.

Finally `CriticalPairsStatement` supplies the two series implications. The defining formula for the unitary signs gives `special = false` in the Mok branch. In each series the proof embeds the principal and companion outputs in the corresponding disjunctions and splits on the singleton condition for the unconditional union.
