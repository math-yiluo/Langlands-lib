# Entrywise action on the parabolic orbit measure

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data and the module topology over a field \(F\) with a topology.
Fix an \(F\)-algebra automorphism \(\sigma\) with \(\sigma^d=1\) for
a nonzero natural number \(d\). Fix two standard block shapes of
\(\mathrm{GL}_n(E)\) and a permutation representative of a parabolic orbit.
Inclusion of the nested kernel into \(\mathrm{GL}_n(E)\) commutes with
entrywise action, so the same power acts trivially on the kernel.
The permutation representative is fixed, making the nested radical
intersection invariant.

The periodic quotient automorphism theorem applies to the kernel and
its closed intersection, using the two Haar measures and compatible
quotient measure in `ParabolicOrbitIntegralMeasures`. It gives
`ParabolicOrbitSigmaMeasurePreserving`: the inverse entrywise map of the
actual left quotient preserves the supplied quotient measure, with no
scalar adjustment. This is the change-of-variables
input for the fixed Bruhat pieces in Rogawski's proof of Lemma 8.1,
*Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math.
Soc. 309 (1988), p. 222.
