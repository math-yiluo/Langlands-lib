# Selecting simultaneous classes in one semisimple fibre

In James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), (2.4), pp. 27–28, the rational component
stabilizer acts on the unipotent coordinate. Equation (2.6), p. 30, then
uses classes modulo central units. The following bijection isolates the
indices in this latter sum over one rational semisimple class in the
quotient group, as needed for *A stable trace formula II. Global descent*
(`arthur-stable-trace-formula-II`), (1.4), pp. 12–13, and (2.8), p. 25.
It is a derived description of the indexing sets.

`SimultaneousClass.index` maps a simultaneous class at a basis label to
the rational class of the image of its semisimple part. A representative
at the label proves the required localization. `fibreSum` sums any given
contributions on the fibre of this map.

Fix an orbital class, a bounded semisimple lift representing $d$ and
hyperspecial levels outside $S$. Suppose the rows at that lift are
complete for pairs meeting the levels and $L$ is a selection at the
orbital label modulo central units. `InvariantTerm.Rows.Selection.classEquiv`
sends each member of $L$ to its simultaneous class over $d$. The orbital
label may be read in another distribution basis on the same test space
because the map only uses the underlying orbit.

Injectivity follows from uniqueness in the selection. For surjectivity,
start with a rational representative of the simultaneous class and use
`RationalPair.normalize` to put its semisimple part at the fixed lift.
Completeness gives a row conjugate up to the local neutral component.
The equality of orbital classes under simultaneous equivalence gives its
label. Coverage by $L$ then supplies the required selected row. In
particular this fibre is finite even without any assumption on the other
fibres. `fibreSum_eq` reindexes the sum along the equivalence when the
class contributions at selected rows are their masses times one common
scalar, allowing a change of orbital normalization.
