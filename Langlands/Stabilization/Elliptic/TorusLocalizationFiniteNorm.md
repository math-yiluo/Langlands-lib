# The norm of a local cocharacter

For an action on a torsion-free lattice through a finite quotient, the sum of the actions of coset representatives is independent of right translation. Indeed the subgroup acts trivially and right translation permutes the cosets. The sum therefore descends to the coinvariants. Applying this map to an integer annihilating a torsion class shows that its representatives have zero norm. This is `norm_eq_zero_of_torsion`.

If the torus splits over the chosen global extension, every local geometric cocharacter comes from a cocharacter over that extension by the chart and `towerExtension`. By `finite_restrict`, an element fixing the completed extension acts on such a cocharacter through the identity. This proves `completedLevel_fixes` and permits the preceding norm argument at the completed level. `finite_norm_zero` reindexes the sum by `quotRes_bijective`, uses equivariance of the chart and then injectivity to obtain the zero norm in the lattice over the global splitting field.

Finally `exists_completion_fundamental` uses the fundamental classes of the arithmetic local class formation and surjectivity of the map from unit cocycles to their cohomology classes to obtain a representative for the completed extension.
