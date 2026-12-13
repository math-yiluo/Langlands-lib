# Disjointness of real Langlands quotients

`Langlands.RealReductive.langlandsQuotientInjective` proves both directions
of `LanglandsQuotientInjectiveStatement` for a real reductive group of inner
type. The proof applies `langlandsDisjointnessFromInputs` with
`langlandsDecomposition`, `inductionBasicStatement`,
`temperedOppositeIntertwining`, `temperedOppositeCoefficientLimit` and
`inducedClosedChamberGrowth`.

Given equivalent quotients, the reduction transports both inducing data
into standard position relative to one minimal parabolic pair, retaining
a common irreducible quotient. There the closed-chamber growth bound and
the opposite intertwiner's coefficient limit identify the parabolic and
the complex parameter. A shared nonzero matrix coefficient identifies
the irreducible unitary inducing representations. Undoing the two changes
of position gives conjugacy under the maximal compact subgroup.

Conversely, compact conjugacy transports both quotient maps to the same
standard module. Uniqueness for that datum gives an equivalence of the
quotients. The standard-position comparison follows Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.4.8–4.9, printed pp. 85–87.
