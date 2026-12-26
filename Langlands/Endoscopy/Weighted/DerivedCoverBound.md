# The exponential bound on a simply connected derived cover

`WaldspurgerGroupBound.of_isogeny` transfers the two numerical tests of `LocalExponential` from the target of an isogeny of smooth affine groups to its source. This is a consequence of the dimension formula for smooth groups related by an isogeny and of the behavior of split tori under finite homomorphisms.

Given any closed split torus in the source over the algebraic closure, take its schematic image in the target. `IsTorus.exists_isogeny_finiteHomImage` gives a closed split torus there and an isogeny from the original torus to it. Their Lie dimensions agree, so after choosing split coordinates their numbers of factors agree. This transports the totient test for the given torus. The Lie dimension test is unchanged by the original isogeny.

`WaldspurgerGroupBound.of_derivedCover` first restricts the ambient bound to the derived subgroup, whose inclusion is closed by `HomImage.isClosedSubgroup_of_mono`. It then uses the isogeny result on the simply connected cover. In particular the bound can be restricted further to a closed Levi subgroup of the cover.
