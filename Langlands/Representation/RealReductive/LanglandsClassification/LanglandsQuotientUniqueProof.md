# The kernel of the Langlands intertwiner

`Langlands.RealReductive.langlandsQuotientUnique` proves
`LanglandsQuotientUniqueStatement` for real reductive groups of inner type.
For each Langlands datum, `temperedOppositeIntertwining` gives a nonzero
intertwiner \(j\) into the opposite induced module. Its integral formula
holds after pairing the smooth sections with compact-finite vectors of the
inducing representation. `temperedOppositeCoefficientLimit` computes the
normalized ray limit using the same scalar integral.

The proof applies `langlandsQuotientUniqueFromScalarFormulas` to these two
results. If a proper stable submodule contained a vector outside \(\ker j\),
the limit formula and irreducibility on the zero Levi would force every
compact-finite vector orthogonal to that submodule to vanish. Admissibility
and the closure argument supply a nonzero such vector. Thus every proper
submodule lies in \(\ker j\), which is itself proper since \(j\ne 0\).
The quotient by this kernel is irreducible, and every irreducible quotient
map has that same kernel.

This is the cyclicity argument of Miličić in Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.4.4–4.6, printed pp. 84–85.
