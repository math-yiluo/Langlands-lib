# Cyclotomic reduction for quasi-split inner E₆ with torus splitting

Assume the maximal-torus cocycle order bound and cyclotomic splitting for torus cocycles. For quasi-split inner groups of type E₆ over totally complex number fields, vanishing on covers of prime degree two or three then implies vanishing on all finite Galois covers.

Steinberg torus reduction gives a torus cocycle after a finite Galois refinement. The closed torus embeds in a maximal torus, so the order bound applies to its image there. Cyclotomic splitting makes this image trivial on the full pullback to a finite cyclotomic extension. The Galois character on the primitive root embeds the extension's Galois group into the group of units modulo the order of the root. Its degree divides the totient of that order, which has only 2 and 3 as possible prime factors by the product formula for the totient. The refined original cocycle is cohomologous to the image of the torus cocycle and thus also becomes trivial over this extension.

Finite field extension preserves total complexity, quasi-splitness, simple connectedness and absolute almost-simplicity. A common separable closure compares the two actual Cartan numberings and intertwines the star actions. Local vanishing then holds for every group in this class. `numberFieldAbelianCoverVanishing` applies to the cyclotomic extension using the prime-degree input. Inflation and restriction descend triviality of the refined original cocycle, which implies triviality on the starting cover.

`NumberFieldInnerTypeE6CyclotomicReductionFromSplittingStatement` specializes the same argument to the inner quasi-split class. The star comparison preserves triviality of the action on the numbered vertices, so the prime-degree input is required only for inner forms.

This is the finite-cover form of the quasi-split E₆ argument in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 375–382, especially the abelian extension and prime tower on printed pp. 377–378. [Chapter 6](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
