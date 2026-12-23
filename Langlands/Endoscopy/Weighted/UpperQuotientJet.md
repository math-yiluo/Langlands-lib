# Rational quotient jets over an unramified stage

Fix an integral rational regular parameter over $F$, represented by $X$.
Choose $n$ satisfying `LeviJetDepth` for $X$ and the Levi root set $S$.
The same $n$ works after every unramified stage. The product over $S$
commutes with the identification of separable closures by multiplicativity,
and `valuation_ge_nat_iff` transports the root and product tests at the same
natural depths. In particular this choice of $n$ precedes the choice of any
basic invariants upstairs.

Consider a stage of degree one modulo the order of the finite group
$\Gamma$ acting on the data, so the specified unramified quotient transports
to the upper field. Use a finite coefficient field in the upper field,
a reduced Levi datum with finite root set and finite free lattices, a chart
matching the two actions up to the Levi Weyl group, and homogeneous
invariant generators. Assume good characteristic for the Levi base and
invertibility of the ambient Weyl group order in the lower separable closure.

`exists_parameter_of_generatorJet` starts from a rational quotient point
upstairs. `SameGeneratorJet` requires agreement with the scalar extension
of $X$ on each generator to depth $m^2n$, with $m$ the order of the
ambient Levi Weyl subgroup. The theorem produces an integral rational
regular parameter $c$ agreeing to that depth on all invariants. There is a
unique representative of $c$ giving the specified point and satisfying
`ToralMatch` to depth $n$ with $X$.

Indeed `RegularQuotientJet` gives an integral ambient regular lift upstairs.
`RationalQuotient` turns its orbit into $c$. The finite generator test and
chart comparison give `RegularParameter.SameJet` with the scalar extension
of the original parameter. Apply `existsUnique_match_of_sameJet` and use
constancy of quotient evaluation on the orbit to recover the specified
point. Existence of a global section with these coordinates is a separate
geometric question.
