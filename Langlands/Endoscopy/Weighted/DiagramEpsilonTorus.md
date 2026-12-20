# The torus containing the endoscopic torsion point

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 151–152, invokes the unramified diagram construction of [9].
In the manuscript of [9], *L’endoscopie tordue n’est pas si tordue*
(integrals), this is §5.9(ii), pp. 69–70.
The torus \(T^\flat\) there is rational and contains the endoscopic
coordinate of \(\epsilon\). `DiagramEpsilonTorusStatement` isolates
this part of the construction by using the connected centralizer.

Let \(H\) be connected reductive over a nonarchimedean local field \(F\)
of characteristic zero with reductive integral model \(M\). The coordinate
\(\epsilon\) is in \(M(\mathcal O_{F^{\rm nr}})\) inside \(H(F^{\rm sep})\).
Its order is prime to the residue characteristic and each
\(\sigma(\epsilon)\epsilon^{-1}\) is central. This last condition allows
the central cocycle of the endoscopic space.

The statement asks for an \(F\)-automorphism of \(H\) acting on geometric
points by conjugation by \(\epsilon\), extending to an automorphism of
\(M\) and of order prime to the residue characteristic. Its neutral
fixed group \(D\) is connected reductive and has a reductive integral
model \(N\) obtained by intersection with \(M\).

There is a maximally split maximal torus \(T^\flat\) of \(D\) which
is maximal in \(H\), splits over \(F^{\rm nr}\), and has a common model
by intersection in \(N\) and \(M\). All three intersections are in the
sense of [`IsIntersectedModel`](UnramifiedTwistComparison.md), including
rational and unramified integral points. The conclusion includes a
prime-to-residue-characteristic point of this torus over
\(\mathcal O_{F^{\rm nr}}\) mapping to \(\epsilon\).
