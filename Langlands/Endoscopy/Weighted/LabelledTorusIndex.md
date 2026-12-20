# Counting residue characters at a toral label

The normalization in Waldspurger, *Endoscopie et changement de
caractéristique*, §§2.2–2.3 and §3.1.1, formula (1), assigns a mass to
the kernel of reduction. To evaluate the volume of the full maximal
compact subgroup, one also needs the order of its quotient by that
kernel. `LabelledTorusIndexStatement` gives a formula for this order
from a toral label. This is a derived comparison using the tame
coordinates of `LabelLatticeAction`.

Fix a finite residue field \(k\), the homomorphism \(\pi_0\) from
its absolute Galois group, the action \(\rho\) on the based datum,
and the set \(S\) of Levi simple roots. For a label \(l\),
`labelResidueCharacters` consists of homomorphisms
\(f:X\to\bar k^\times\) on the character lattice whose values are
killed by a common positive exponent prime to the characteristic.
For each tame operator \(\tau\) with residue action \(\gamma\) and
each Levi Weyl element \(w\), put \(a=w\rho(\pi_0\gamma)\) on \(X\).
Whenever \(a\) together with the graded action of \(\tau\) fixes
\(l\), require
\[
  f(ax)=\gamma(f(x))\quad\text{for all }x\in X.
\]
`labelIndex` is the `Nat.card` of this set. `labelOrbitIndex`
uses a chosen representative of a label orbit.

Take a tame grading over a local field, compatible quotient maps,
a toral point with label \(l\) and a toral chart on a torus \(T\)
for its geometric point. Assume the Weyl group order is invertible
in \(\bar k\). Write \(K\) for the rational common norm kernel and
\(P\) for `torusPositive`. Then `labelIndex` is positive and equals
\([K:P]\), in particular the set counted is finite. For every
reduction Haar measure \(\mu\) in this chart,
\[
 \mu(K)=\operatorname{labelIndex}(S,\rho,\pi_0,l)
             \operatorname{labelMass}(S,l).
\]
If \(S\) satisfies `IsLevi` for \(\rho\), the same index is obtained
from `labelOrbitIndex` on the orbit of \(l\). Thus one can compare
compact indices for two charts over the same residue field using an
equal label, or an equal label orbit in the invariant Levi case.
