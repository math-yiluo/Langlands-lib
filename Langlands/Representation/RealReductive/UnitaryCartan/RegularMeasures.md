# Measure packages on the regular unitary Cartan

Shelstad's limit on the unitary compact Cartan compares a stable sum at regular points with a signed sum at the limiting point. To use the regular sums, this module builds trace-normalized measure packages on the regular Cartan from a single regular orbit package. The construction uses the finite Weyl parametrization of the ordinary classes in a regular stable class.

A matrix commutes with a diagonal matrix with distinct entries exactly when all its off-diagonal entries vanish. Applying this factorwise shows that the group centralizers at regular diagonal points coincide. The same calculation gives equality of the Lie centralizers, since the skew-adjoint condition is fixed by the signature. `OrbitMeasures.atRegularTorusPoint` therefore uses the same Haar measure, trace density, and compatible quotient measure at every regular diagonal point.

`StableClassMeasures.nonempty_of_regularOrbit` takes the finite quotient of the Weyl group by conjugacy of its torus translates and uses a representative of each quotient class. Every stably conjugate point is regular because the factorwise characteristic polynomials agree. The regular Weyl parametrization then gives exhaustiveness. The common regular centralizer supplies the orbit package at each representative.

`StableClassMeasures.nonempty_orbit` obtains an orbit package at the base point of a stable class by transporting the package of its ordinary representative. It uses conjugation transport and left invariance of the ambient measure.
