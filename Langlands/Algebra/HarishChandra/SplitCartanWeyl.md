# Reflections of a complex split Cartan

`IsSplitCartan.exists_reflection_lieEquiv` applies the rank-one formula
`exists_reflection_lieEquiv` to the abelian Cartan subalgebra. The product
of adjoint exponentials acts by \(y\mapsto y-\alpha(y)h_\alpha\), as in
Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972),
§7.2, pp. 32–33.

`IsSplitCartan.finite_rootReflectionGroup` specializes
`rootReflectionGroupFinite` to the complex field. The splitting gives
the adjoint weight decomposition and `IsSplitCartan.hasCentralRadical`
supplies the reductivity hypothesis.
