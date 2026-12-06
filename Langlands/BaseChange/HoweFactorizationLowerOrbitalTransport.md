# The descended orbital integral in restriction coordinates

Let \(K/F\) be a finite extension of \(p\)-adic fields, let \(E/F\) be an
unramified Galois subextension and let \(D\) be an intermediate field.
Put \(M=ED\) and let \(\kappa\) have kernel \(N_{E/F}(E^\times)\).
Suppose the matrix \(z\) represents multiplication by \(a\in K^\times\)
in the \(D\)-coordinates of the commutant and the coordinate basis
identifies the original integral lattice with the standard integral
\(D\)-lattice.

`howeFactorizationLowerOrbitalTransport` chooses integral bases of
\(M/D\) and \(K/M\).
`howeFactorizationLowerOrbitalTransportInBases` takes these bases as
inputs. The restriction of the
multiplication matrix from \(M\) to \(D\), read in the rank of \(z\), is
\(gzg^{-1}\) for an integral invertible matrix \(g\). With lower
character \(\kappa'=\kappa\circ N_{D/F}\) and the pushed-forward
centralizer and quotient measures, the weighted orbital integrals at
these two representatives agree on every test function. In the
prescribed bases, applying the conjugator to any matrix of the
commutant action gives the matrix of the same operator in the tower
basis. The tower basis depends only on the two integral bases and the
upper identification of \(K\) with the column space.

The proof transports the tower basis to the column space and applies
`exists_integralChangeOfBasis` to the two integral coordinate systems.
The rank equality comes
from the tower formula and the equivalence between the commutant
module and \(K\). The determinant of the conjugator is a valuation
unit, so it belongs to \(N_{M/D}(M^\times)\), the kernel of
\(\kappa'\). Transport of the quotient measure is by left
multiplication by \(g\). The conjugation maps on the centralizer and
quotient preserve compatibility, and the determinant factor in the
weighted orbital integral is one.

This derives the coordinate and measure transport for the lower
orbital integral in J.-L. Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, VII 1–2
(printed pp. 886–887), from the restriction-coordinate choices in
II 1 (printed p. 856) and the orbital comparison in VI 4 (printed
pp. 885–886).
