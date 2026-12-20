# Recovering a spherical form from a radial trace

`KPRadialSphericalStatement` concerns a split-centre-trivial cuspidal realization over a totally complex number field with compact additive adelic quotient. If the trace of its infinite operator on an initial ordinary radial kernel is nonzero, the realization contains a nonzero vector fixed by the standard infinite compact subgroup.

## Proof

In `kpRadialSpherical`, each compact element has unitary matrix coordinates. Left invariance of the initial radial kernel and left invariance of Haar measure imply that the image of its integrated operator consists of compact-fixed vectors. A nonzero trace gives a nonzero vector in that image.

`sphericalAtInfinity_of_infiniteFactor` transports this vector by the isometric occurrence of the infinite factor in the cuspidal closure and the canonical isometry from the Hilbert completion of the automorphic realization onto that closure. Both maps respect compact translations. To recover an actual form, choose a form pairing nontrivially with the transported vector by density. Its compact orbit spans a finite-dimensional invariant subspace. Orthogonally project the fixed vector onto this subspace. The pairing ensures the projection is nonzero, and uniqueness of orthogonal projection and unitarity ensure that the projection remains fixed. Injectivity of the map into the completion gives the desired form.

This is an internal consequence of compact finiteness of automorphic forms, the canonical realization completion and the invariance of the matched radial powers.
