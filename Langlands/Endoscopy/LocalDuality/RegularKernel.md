# A z-extension adapted to a splitting field

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of
Theorem 1.2 on p. 369, chooses a z-extension whose kernel is induced from a
split torus over a field that also trivializes the given cohomology class.
The field convention in §1 is characteristic zero. `RegularZExtensionStatement`
is a separate algebraic assertion for connected reductive groups over an
arbitrary field, including the positive characteristic used by Ngô.

For each such $G/F$ there must be an auxiliary torus $S/F$ such that for
**every** finite Galois extension $E/F$ splitting $S$, there exists a
z-extension $H\to G$ with kernel $Z$ satisfying `HasRegularBasis F E Z`.
This means $Z_E$ is split and the character lattice admits a basis
$b_{\tau,i}$ indexed by $\operatorname{Gal}(E/F)\times I$, with $I$ finite
and $\sigma b_{\tau,i}=b_{\sigma\tau,i}$. In particular the basis orbits
are free. The auxiliary torus is chosen before the field so that additional
finite splitting requirements can be imposed by enlarging the field.

The formulation comes from the central cover construction of z-extensions.
One can take the auxiliary torus to contain the central kernel of the map
from the product of a central torus and a simply connected cover of the
derived group. Over a field splitting that auxiliary torus, the regular
permutation module on each basis element of its character lattice maps onto
the lattice by sending translated generators to the corresponding translates.
Dually this supplies the desired ambient torus for the central pushout. The
module states the result and does not assume a cohomological lifting property.
