# Weyl comparisons from normalized descents

The transfer and restriction comparison in Arthur, *A stable trace
formula I*, §10, pp. 139–140, motivates applying the regular descent
calculation on the original places to pairs of Weyl positions. The
constructions here specialize `UnipotentDescentGenerators` to the
linear families of `UnipotentWeylGenerators`.

`Common.Descent` applies `DistributionBasis.ByDescent` to the difference
of the right and left pullbacks to the common presentation. For linear
families `generators_of_descent` applies `null_of_descent` to each input.
This gives the whole input space as a generating set for the stable
nullity assertion, even when the generators for the descent calculation
vary with the regular class.

`Products.Descents` asks for that calculation for every product position
on visible reference indices and for each flag on indices that are visible
or have nonzero stable flag contribution. `Descents.generators` uses
`applyRows_linear` on the product families and `flag_linear` on the flags.
It supplies `Products.Generators` given the additional detection condition
for invisible indices with nonzero stable flag contribution. The product
rows, common pullbacks, linear test choices, descent conditions and
this detection condition are inputs to the implication.
