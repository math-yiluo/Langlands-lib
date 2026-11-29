# Finite descent of a product of full matrix charts

`finiteSplitProductDescent` starts with an algebra isomorphism from the scalar extension of a finite-dimensional algebra to a product of full matrix algebras over a Galois extension. It generates a finite Galois intermediate field from the finitely many matrix coefficients of the images of a base-algebra basis. Linearity puts the image of every element of the base algebra in those restricted matrix rings.

The restricted representation extends by tensor product to the new intermediate field. After including matrix entries into the original extension, this map agrees with the original chart, so it is injective. The dimensions agree by the scalar extension dimension formula and the dimensions of the matrix factors. The resulting isomorphism preserves the matrix coordinates on the base algebra. This extends the one-matrix argument in `Langlands.Algebra.CentralSimple.FiniteGaloisDescent` to finite products with independent universes.

`FiniteGaloisSplitProductDescentStatement` states the same formula with finite-dimensionality of the algebra and a Galois extension.
