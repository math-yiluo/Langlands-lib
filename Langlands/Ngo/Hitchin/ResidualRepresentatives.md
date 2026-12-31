# A proper parameter scheme for residual representatives

In the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.15.1, p. 85, the two factors of the residual quotient come
from the local Springer spaces and the global Picard stack. This module
constructs a family on a proper scheme meeting the orbits in the loop
presentation, conditional on separate bounds and families for these
factors.

`ResidualProduct.exists_productFamily` takes a map from a scheme $U$ to
the local quotient scheme and an object over $V$ of the quotient of the
framed group by changes of frame. As in `ResidualFamily`, the frame group
and the residual acting group are affine, flat and locally of finite
presentation, and the frame action is multiplication via the marking map.
Pull the inputs back along the two projections of $U\times V$ over the
base and apply `exists_family`. The projection identities for paired
points and the comparison for successive pullbacks give the restriction
formula on all tests presenting the second object by a frame.

`LoopQuotient.representatives` uses the geometric setup, quotient data
and gluing compatibility of `LoopQuotient.quotientPoints`. Take
`LoopBounds` with proper local and global parameter schemes. Require a map
from the local scheme realizing the reductions of its prescribed points,
and a family in the quotient by frames over the global scheme. At each
geometric base field point of the global scheme, some frame must present
the restriction and have underlying torsor isomorphic to the prescribed
one. Applying the product construction gives a family whose value at a
pair of points is identified with the chosen representative by
`FrameModel.changeFrame`. Now `LoopBounds.representatives` gives
properness of the parameter scheme and the orbit coverage. The module
does not infer properness of the quotient itself.
