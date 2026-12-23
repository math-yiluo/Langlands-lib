# Concentration across support categories of the same rank

The identity component of the group in AGIKMS, Appendix B, can act
reducibly on a full representation. Its summands may have different
cuspidal supports. This calculation extends `RationalConcentration` to
the common rank condition of `RationalTerminalRank`.

For a finite decomposition of the smooth category into blocks,
`ParabolicFamily.blockTerminal` projects degree \(k\) of the complex of
\(A\) to degree \(k\) for one block of \(A\), then divides by boundaries.
`mem_boundary_iff` identifies the common kernel of these maps with the
boundaries of the original complex. Indeed the maps factor through the
quotient by boundaries of \(A\), where they are the maps of the terminal
functor on the block projections. These are jointly injective since the
functor is additive and the sum of the block projectors is the identity.

`concentrated_of_blocks` assumes admissibility of the degrees and
concentration at \(m\) on each block with nonzero inclusion. A cycle below
\(m\) maps to a boundary on each such block, and a zero inclusion forces
a zero projection. The kernel criterion gives exactness. Above \(m\),
the same joint injectivity argument applied to the individual normalized
induction–Jacquet functors gives vanishing.

`RationalChart.concentrated_of_rank` uses the rational decomposition into
association classes. If every irreducible subquotient has rank \(t\), the
inclusion of a block with representative of cardinality different from
\(t\) vanishes by `rationalAubertSupport_hom_zero`. Each remaining block
has finite length and belongs to one support category, so is concentrated
at \(|\Delta|-t\). The degrees for the whole object are admissible by
finite length. `Matches.exactTerminal_of_rank` transports this result to
a full representation whose restriction satisfies `restrictionRank`.
