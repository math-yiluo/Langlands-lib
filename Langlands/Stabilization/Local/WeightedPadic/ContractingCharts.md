# Inverse contracting points for a pair of source charts

This is an internal geometric criterion for `OrdinaryExponents` in [JacquetConstituents](JacquetConstituents.md). All groups and charts have the same field convention as there.

`ContractingPoint Q z` asks for a split component $a:A\to N.G$ of the Levi and a cocharacter $c$ of $A$. Composed with $a$ and the Levi embedding of $Q$, it must define exactly the radical of $Q$ as a dynamic unipotent subgroup functor of the ambient group. The central point $z$ must equal $a(c(x))$ for a field element of order one in the additive valuation.

`ContractingCharts` requires that for every proper chart $Q$ between sources with admissible characters there are a second chart $R$ with the same embedded Levi and twisting origin and a central point $z$ contracting for $Q$ whose inverse is contracting for $R$. Properness is the strict drop of Lie dimension. These choices are independent of representations. The two existential witnesses for the split component and cocharacter need only produce the specified inverse points.

`ContractingReduction` states that this geometry implies the assertions on ordinary irreducible Jacquet constituents. The motivation is the evaluation of a nonnegative root combination on a defining cocharacter in [ContractingCocharacterUnitaryExponent](../../../Representation/Exponents/ContractingCocharacterUnitaryExponent.md). This evaluation detects zero in the cone. Hence the unitary part and the strictly contracting part should be distinguishable by one central action, while the inverse point should give the opposite weak bound. The statement assumes the existence of the charts.
