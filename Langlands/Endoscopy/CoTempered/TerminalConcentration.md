# Concentration of the terminal complex in a connected chart

For a parabolic family indexed by removed simple roots,
`ParabolicFamily.Concentrated` at \(m\) asks that all homogeneous degrees
be admissible, that the complex be exact in degrees below \(m\), and that
the individual terms above \(m\) vanish. This is an internal criterion for
the twisted Euler calculation of the terminal representation in AGIKMS,
Appendix B, §§B.4–B.5.

`FamilyChart.concentrated` transfers the criterion from coordinates
related by a topological group isomorphism carrying all the parabolics,
Levi factors and unipotent radicals to their counterparts. The family
chart identifies the terms and gives an equivariant linear equivalence
on each homogeneous degree. Admissibility is invariant under these
identifications. The comparison on degrees commutes with the
differentials and maps the incoming boundaries onto one another.
Thus a cycle below \(m\) has image in the boundary space and, by
injectivity, is itself a boundary. Square zero gives the reverse
inclusion. The term comparisons transfer vanishing directly.

`ParabolicFamily.Concentrated.terminal` deduces admissibility of the final
quotient from that of degree \(m\) by surjectivity of the quotient map
and cofinality of compact open subgroups. `ComponentEuler.exactTerminal_of_chart`
then gives `ExactTerminal` for the full extension from the three connected
hypotheses on the pullback of the restriction in the chosen chart.
