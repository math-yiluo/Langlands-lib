# A nonzero map from the overlap of two segment socles

`OverlapConfig.exists_ne_zero_of_identityPiece` starts with a surjection
from the normalized Jacquet module of the reverse product to the identity
geometric piece. It uses `nonempty_geometricPieceEquiv` to identify the
piece with a tensor on the target Levi. The tensor of the two supplied
surjections then gives a surjection onto the exterior tensor of the
target union and intersection blocks.

Each target block is irreducible, so the exterior tensor is nonzero.
`exists_ne_zero_to_normalizedParabolicInduced` applies the orbit-map
direction of normalized first adjointness to the resulting nonzero Jacquet
map. The resulting intertwiner is the map used in step (2) of Zelevinsky's
Proposition 4.6.
