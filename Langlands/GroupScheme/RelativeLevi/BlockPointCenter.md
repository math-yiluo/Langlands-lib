# The centre in block coordinates

`BlockCoordinates.BlockScalar` asks that every matrix be diagonal with diagonal entries constant on each fibre of its block label. The multiplier coordinates are arbitrary. `BlockPointModel.mem_center_iff` identifies this condition with membership in the scheme-theoretic centre on every test scheme.

The proof is the elementary transvection argument for scalar matrices applied to the support condition of `BlockPointModel`. For distinct indices $i,j$ take the matrix $1+E_{ij}$ in each factor where the labels agree and the identity elsewhere. Replacing the added entry by $-1$ gives the inverse, so both directions are supported. The lifting property realizes this unit as a point of the group. Commutation with $1+E_{ji}$ at position $(i,i)$ forces the off-diagonal entry at $(i,j)$ to vanish. Commutation with $1+E_{ij}$ at position $(i,j)$ equates the diagonal entries. The remaining off-diagonal entries vanish by support.

Conversely a block scalar commutes with every supported matrix by the formulas for left and right multiplication by a diagonal matrix. This condition is preserved by ring homomorphisms. Naturality and faithfulness of the coordinates therefore give commutation after every further test morphism, as required by the centre functor.
