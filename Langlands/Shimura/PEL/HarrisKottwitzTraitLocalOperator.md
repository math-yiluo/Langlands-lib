# The local operator of the Harris trait correspondence

The operator `traitFixedPointOperator` is the endomorphism whose λ-adic trace contributes at a geometric fixed point of `traitFixedPointSum`. The two geometric leg points project to points of the trait level scheme. Geometric Frobenius on the residue closure carries the first-leg point to the second-leg point by precomposition.

The isomorphism `traitFixedPointSectionsIso` identifies the original local section diagram with the sections of the trait coefficients pulled back along the first-leg point. Under this isomorphism, `traitFixedPointOperator_intertwines` expresses the operator as pullback along geometric Frobenius followed by the correspondence coefficient map on the trait.

The proof first projects the agreement relation to the closed fibre. Naturality of absolute Frobenius and its inverse on the residue closure give the relation between the two leg points. The finite-field model comparison computes the local operator in the closed-fibre diagram. Naturality of section pullback and the inverse-image composition laws then transport both maps to the trait diagram. The trace sum itself expands by definition.
