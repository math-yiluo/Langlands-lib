# Essential square-integrability for quasicuspidal representations of local covers

`KPQuasicuspidalSquareIntegrabilityStatement` concerns a central extension of
GLᵣ(F) by μₙ(F) with local splitting data, where F is a nonarchimedean local
field, r is positive and n is nonzero in F. Suppose an irreducible smooth
complex representation has zero coinvariants for the lifted unipotent radical
of every proper standard parabolic. For any Borel Haar measure on the quotient
by the centre, it admits a twist by a character with open kernel that is
square-integrable modulo the centre in the sense of
`SmoothRep.IsSquareIntegrableModuloCenter`.

This is an internal consequence of compact support on the kernel of the
determinant order (`CoverQuasicuspidalCoefficients`) and unitarization of the
central character (`KPCentralUnitarization`). It supplies the integrability
hypothesis for the quasicuspidal case of the metaplectic correspondence.
The statement requires neither genuineness nor admissibility as a hypothesis.
