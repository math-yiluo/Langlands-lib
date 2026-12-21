# The stabilizer of the first isotropic vector

With coordinates $(x,y,z)$ and diagonal pairing $P$, let $e=(0,1,0)$ and
$f=(0,0,1)$. An isometry fixing $e$ preserves $z$ by pairing with $e$.
Assume the diagonal coefficients are units. Right linearity, proved in
`planeIsometry_right` from separation by the pairing, gives the first block
of its value on every vector as $Lx+pz$, where $p$ is the first block of
the image of $f$ and $L$ is `planeNullBlock`.

This formula makes $L$ multiplicative on the stabilizer. Applying it to the
inverse gives invertibility, and pairing vectors with $z=0$ gives preservation
of $P$. Thus `planeNullProjection` maps into the diagonal isometry group.
`planeNullSection` extends a diagonal isometry by the identity on the plane.
Both maps are continuous for the induced general linear topologies over a
topological base ring with finite free coefficient algebra, by evaluation.

Writing $gf=(p,r,1)$, we have $P(p,p)+r+\sigma(r)=0$. Pairing with $gf$
recovers the middle coordinate once the other two are known. This proves
`planeNull_ext`, uniqueness from the projected isometry and the opposite
column. For symmetric diagonal entries, conjugating `planeShear` by the plane
swap gives `planeNullShear` in the kernel with precisely that column.
