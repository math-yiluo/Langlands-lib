# Dualization of a cocharacter complex

`CocharacterComplex` records two abelian groups $X,Y$ with actions of $W$ and an equivariant differential $X\to Y$. Its intended application is to cocharacter lattices, though the constructions in this module require no freeness.

The contragredient action on a dual point or a form is precomposition by the action of the inverse group element. Dualization exchanges the two degrees, so `dual` goes from the dual of $Y$ to the dual of $X$. `logarithms` does the same with complex forms. Both differentials are pullbacks by the original differential. Equivariance follows by evaluating at a lattice vector.

The exponential of `LatticeExponential` gives a map of complexes. The dual complex has a specified regularity predicate on its cochains. As in `TorusLogCup.onCycles`, the target of the exponential uses `WeylCup.restrict` along the identity, allowing arbitrary logarithmic lifts while leaving the actions unchanged.

A map of cocharacter complexes induces maps on dual points and logarithms in the reverse direction by precomposition. For dual points one supplies preservation of the given regularity predicates. In both cases the commuting square and the equivariance equations follow by evaluation from the original map.
