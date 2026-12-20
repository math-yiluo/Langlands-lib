# Regular cameral evaluation after twisting by a line bundle

The construction combines the identification over the regular semisimple
locus of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4
(pp. 33–37), with the choice of lift in §4.10 (pp. 71–72) and Proposition
5.5.1 (p. 98). To use the identification for the line twist, a change of
line frame must scale both the lift and the group point without changing
the evaluation in the given outer frame.

`cameralTorusChart_respectsDilation` derives this property from
`CameralDilationStatement` for a regular evaluation and a compatible
group dilation. The scaled parameter is a map to the quotient bundle.
Its domain and the test obtained by composing its underlying map with
the bundle projection agree over the curve via the identity on the
underlying scheme. Restrict the scaled cameral frame along that map.
Its lift scales by the given unit and its outer section stays fixed.
Apply the scalar law to this frame, then use naturality of evaluation
and pullback of functions along the identity.

Given also `TwistedTorusChartStatement`, an outer frame representing the
outer torsor, and a Weyl action, `cameralLineChart` takes the chart supplied
by that statement using this scalar law and `cameralTorusChart_respectsDeck`.
`cameralLineChart_spec` gives its formula in line frames and its deck law.
For a finite free character lattice, surjectivity of the toral cover over
the twisted regular locus and of the outer cover gives geometric
connectedness of the restricted twisted group morphism by
`RegularTorusChart.geometricallyConnected`. Both comparison statements
are hypotheses of this construction.
