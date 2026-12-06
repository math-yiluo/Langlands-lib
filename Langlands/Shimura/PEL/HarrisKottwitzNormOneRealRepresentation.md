# Extension of a norm-one Hilbert realization for the Harris signatures

Assume \(3\le n\) or that there is a real place other than
`C.distinguished`. In this range the real multiplier \(\nu\) is positive,
so the Library's slice \(\nu^2=1\) is the group \(\nu=1\) used by Kottwitz.
The signature unitary product gives its matrix chart and matrix stabilizer.
See Section 1 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (1992), printed pp. 654–655 (PDF pp. 2–3).

A `NormOneRealRepresentation` gives a continuous topologically irreducible
Hilbert action, admissibility for the matrix stabilizer, and a compatible
Lie action on the stabilizer-finite vectors. The derivative condition tests
the unitary exponential curves at \(t=0\) for every real unitary Lie
direction and stabilizer-finite vector in the ambient Hilbert norm.

`HarrisNormOneRealRepresentationExtensionStatement` gives a
`RealRepresentation` realizing the extension by a continuous central
character with a derivative at \(t=0\) along the positive scalar exponential
\(e^t\). The extension uses the character on positive scalars and recovers
the original action on \(\nu^2=1\).
`NormOneRealRepresentation.extend` uses the original Hilbert space.
Continuity and topological irreducibility transfer along the norm-one and
scalar decomposition. Admissibility transfers by restriction of compact
intertwiners.

The two finite-vector submodules of the Hilbert space are equal, and the
canonical linear equivalence between them intertwines the compact actions.
Conjugating the extended Lie action by this equivalence transfers the
Harish-Chandra module axioms. The finite-vector condition transfers by mapping
orbit spans. Continuity and differentiation of matrix coefficients transfer
by composing linear functionals with the inverse equivalence, and covariance
transfers by intertwining. The ambient derivative follows from the
norm-one exponential comparison and the scalar character derivative, since
the finite-vector equivalence preserves the underlying Hilbert vectors.
