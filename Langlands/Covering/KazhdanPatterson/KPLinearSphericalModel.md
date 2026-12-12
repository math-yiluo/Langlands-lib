# The spherical model for the ordinary general linear group

`linearSphericalModel` realizes `CoverSphericalModel` on \(GL_{m+1}(F)\)
with degree one. The projection is the identity, the central map is the
scalar embedding, and the integral and unipotent splittings are subgroup
inclusions. The character is assumed trivial on scalars in the integral
subgroup.

The lattice map sends an exponent tuple \(b\) to
\(\operatorname{diag}(\varpi^{b_i})\). Addition of exponents gives
multiplication of diagonals, and conjugation by permutation matrices
permutes the coordinates. The constant exponent one maps to the scalar
\(\varpi\). Every element above a uniformizer-power diagonal is that same
diagonal, which gives the lattice branch of the support dichotomy.

This realization supplies the degree-one case of the spherical Cartan
construction used in D. Kazhdan and S. J. Patterson,
*Towards a generalized Shimura correspondence*, Advances in Mathematics
60 (1986), 161–234, §3, Theorems 3.3 and 3.4.
