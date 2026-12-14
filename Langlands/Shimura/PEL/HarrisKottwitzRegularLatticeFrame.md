# Equivariant coordinates from lattice generators

`RegularLatticeFrame` identifies a lattice in the left regular module with a lattice in a representation, equivariantly over the coefficient field. The motivating case is the comparison of the Harris reference lattice with the descended dual Dieudonné lattice.

Suppose both lattices span and both spaces have the dimension of the algebra. If the two lattices are orbits of vectors under the same subset of the algebra, their orbit maps from the full algebra are surjective by spanning and bijective by dimension. `ofGenerators` composes the inverse of the first map with the second. Associativity gives left equivariance and the two orbit conditions give the lattice criterion.

Pulling back a pairing along this frame preserves nondegeneracy, the left adjoint relation and lattice self-duality. Given a right multiplication isometry of the original lattice from its reference form to the pulled-back form, `correct` composes the frame with this multiplication. The resulting frame respects both pairings and retains equivariance and lattice compatibility.
