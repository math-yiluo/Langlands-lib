# Transporting finite cup data

`Langlands.Ngo.Counting.orbitCupChange` proves `OrbitCupChangeStatement`.

Let $E$ split the torus. Scalar extension from $E$ to either separable closure is bijective on cocharacters. Pull the given character back to the lattice over $E$ and use the inverse of the second extension to define its transport. The two field embeddings agree through $e$, so corresponding automorphisms have the same restriction to $E$. Equivariance of the two lattice extensions proves fixedness, and surjectivity of the second extension proves uniqueness.

To compare `IsSplittingMap`, extend the tensor evaluation point from $E$ and then change coefficients by $e$. This agrees with direct extension to the second closure. Together with the restriction identity and `CarriesOrbitCocycles`, this shows that composing a splitting comparison with $r$ gives a splitting comparison over the second closure.

The finite local invariant is independent of the closure. Write a relative degree-two class as the class of a splitting chart by `exists_relativeClass_eq`. For each closure, `brauerContinuousEquiv_at_chart` identifies its inflation with the image of the same Brauer class over the ground field. `invariant_brauerEquiv` then gives the same value in both cases.

Take one evaluation over $E$ from `finiteTorusDuality`. The finite character, exponential boundary and tensor cocycle remain unchanged. The parameter identity and the two comparisons above carry these witnesses to the same cup value over the second closure. Finally the class maps in `torusDuality` make the evaluation unique in each closure, giving the equivalence for every proposed value.
