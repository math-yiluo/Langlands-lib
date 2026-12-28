# Factoring the discriminant out of the full Levi stable value

`fullLeviUnitSum` proves `FullLeviUnitSumStatement`.
The full row has no proper induced parameters by `FullLevi.isEmpty_proper`.
Thus `StableTower.stable_leaf` evaluates the stable recursion as a single
class sum with trivial character. Every induced root belongs to the Levi
subset by `InducedDatum.roots`. Substitution of this full subset lets
`LocalLieFamily.value_univ` remove all Arthur weights.

To evaluate the remaining discriminants, `toralRegular_of_toralOrbit`
applied to the chart gives regularity in the induced coordinates.
`OrdinaryChart.discriminant` identifies each determinant after scalar
extension with the product of the induced root values. The root index
map in the induced datum lands in a node containing the full root set.
It therefore gives an equivalence with the ambient root indices.
`full_rootProduct` reindexes the product using this equivalence and the
compatibility of each root with the character lattice map.

Regularity implies that the product is nonzero. For a nonzero ground-field
determinant of order $n$, the valuation after scalar extension is $n$ and
the normalized absolute value is $q^{-n}$. The lemma `sqrt_abs_rootProduct`
converts its square root to $q^{-n/2}$ using real powers. This gives the
same `toralDiscriminantFactor` for every class. Distributing multiplication
over the finite sum proves the formula with the original quotient measures.
