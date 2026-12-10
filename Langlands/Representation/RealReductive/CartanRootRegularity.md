# Root regularity and the adjoint kernel

`RealReductiveGroup.ker_ad_eq_of_isRegularElement` proves that a root-regular
Cartan element \(X\) has real adjoint kernel equal to the Cartan. The
nondegeneracy of the trace form on the Cartan gives a decomposition into the
Cartan and its trace-orthogonal complement.

In the complexification, intersect the kernel of \(\operatorname{ad}X\) with
the trace-orthogonal complement of the Cartan. The complex adjoint operators
of real Cartan elements commute and preserve this intersection. If the
intersection is nonzero, they admit a common eigenvector there. Its joint
eigenvalues give a linear form vanishing on \(X\). Root regularity excludes any
nonzero form of this kind. If the form is zero, the real and imaginary parts
of the eigenvector centralize the Cartan and hence lie in it by
self-normalization. Trace orthogonality then forces both parts to vanish.
The real decomposition now places every vector killed by
\(\operatorname{ad}X\) in the Cartan.

The roots are the complex adjoint weights of the Cartan, as in Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter IX,
printed p. 310.

The invariance of the trace form also makes the adjoint range orthogonal to
the Cartan. It meets the adjoint kernel trivially, so rank-nullity makes
the range complementary to the Cartan.
