# Ellipticity of regular powers

`kpTraceRegularAlgebraEquiv` identifies the characteristic polynomial algebras of two commuting regular semisimple matrices. By `regularMatrixCentralizerAlgebra`, evaluation identifies each of these algebras with its matrix centralizer. Each image is commutative and contains the other matrix, so the two images are equal.

`kpTrace_elliptic_of_commute` transfers the field property along this equivalence. In particular `kpTrace_elliptic_power` shows that a regular semisimple power of a regular elliptic element is regular elliptic.

`kpTrace_singular_power_at_elliptic` treats extension of scalars from a field of characteristic zero. Suppose the root becomes regular elliptic over the extension. If its power is regular semisimple there, the preceding result makes the characteristic polynomial of the power irreducible there. Irreducibility descends for this monic polynomial and implies separability over the original field. Thus if the power fails to be regular elliptic over the original field, its image over the extension must be singular.
