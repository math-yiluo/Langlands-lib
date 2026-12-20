# Orbits of the extended diagonal form

This is an elementary consequence of the defining formula for
`extendedFramePair`. Write $P$ for `diagonalPair` with symmetric diagonal
coefficients. The triangular map `planeTranslation` takes $(v,y,z)$ to

$$ (v+p y,\ y,\ z-P(p,v)+r y). $$

Its inverse is obtained by recovering $v$ from the first two entries and
then recovering $z$. Expanding the extended pairing shows that the map
preserves it if $P(p,p)+r+\sigma(r)=0$. `planeShear` bundles this isometry.
`planeScale` multiplies the two isotropic coordinates on the left by a unit
$u$ and $\sigma(u^{-1})$, and `planeSwap` interchanges them.

For a vector of level $-(b+\sigma(b))$ with $y$ invertible,
`exists_planeIsometry_unit` takes $p=v$ and $r=\sigma(y)z+\sigma(b)$.
The resulting shear followed by scaling by $y$ sends $(0,1,-\sigma(b))$
to the vector. This argument works over a ring.

Assume every nonzero element is a unit, the coefficients are units, and
the base ring has a half. To move a nonzero vector to the unit chart,
interchange the last two entries if only the last one is nonzero among them.
If both vanish, use `diagonalPair_separates` to choose $p$ with $P(p,v)$
nonzero, shear with $r=-P(p,p)/2$ and then interchange the entries.
`exists_planeIsometry` composes the chart construction with the inverse
of that move. The argument allows the level to be zero.
