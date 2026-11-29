# Quantitative descent of unit intertwiners in finite algebras

Let `F` be a complete nontrivially normed field with ultrametric distance, `E` a finite extension of `F` with an ultrametric norm that restricts to the norm of `F`, and `A` an `F`-algebra with a nonempty finite basis of size `n`. `algebraIntertwinerDescent` proves `AlgebraIntertwinerDescentStatement`: it transfers a bound for a unit intertwiner in the scalar extension of `A` to `E` to a unit intertwiner in `A`. Unit size is the larger of the entry norms of the left regular matrix and its inverse, in the fixed basis of `A` and in its scalar extension. For the fixed bases and field data there is one constant `C ≥ 1` such that, for all `x` and `y` in `A`, every `r ≥ 1` and every unit `h` of the scalar extension with `h x = y h` and size at most `r`, some unit `g` of `A` satisfies `g x = y g` and has size at most `C (r r)^n`.

Expand the unit in a basis of the extension over the base field. Applying the coordinate maps to the intertwining equation shows that each coefficient in the original algebra is an intertwiner. The scalar extension identity for the matrices of left multiplication expresses the given extension matrix using those coefficients. The operator norms of the finite basis coordinate maps bound their original matrix entries. `matrixUnitDescentBound` finds a base-field linear combination whose left regular matrix is a unit with the required size. An element is a unit exactly when its left multiplication is invertible, so the combination gives the desired unit in the algebra.

This provides the finite-extension descent step for quantitative conjugator representatives of the kind used by Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2, Theorem 18.

`AlgebraIntertwinerDescentProperty` gives the underlying proposition before the additional typeclass hypotheses of `AlgebraIntertwinerDescentStatement` are imposed.

`algebraIntertwinerDescent_of_extensionBasis` derives finite-dimensionality of the extension from the supplied finite basis.
