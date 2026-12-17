# Rational points of a geometric toral Lie class

`StableToralClassStatement` describes the regular part of the toral
parametrization used in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §3.7, p. 140 and §5.3, p. 151. See also
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*,
manuscript §1.7, p. 14, and the distinction between the quasi-split
group and inner forms in §3.8, p. 36.

Let \(K\) be an algebraic closure of a characteristic-zero field \(F\).
Use the torus and root datum of a `GaloisPinningData` for \(G\).
A toral vector \(X\) assigns to each integral character a value in
\(K\), additively. In `stableToralClass d X` the rational vectors are
elements of the dual-number Lie kernel of \(G\) over \(F\). After
extension to \(K\) they must be conjugate by \(G(K)\) to the image
of a tangent vector of the geometric torus. Evaluating a character
on that tangent vector gives a unit \(1+\varepsilon X(\chi)\).
The comparison uses the inclusion of the torus and the pullback
equivalence on the dual-number kernels.

For \(X\) nonzero on every root the statement has three parts.

* If the class contains a rational vector, its full Weyl orbit is
  invariant under the simultaneous star action on characters and
  Galois action on values. `IsFixedToralClass` uses precomposition
  by the inverse on characters.
* If \(G\) is quasi-split, this invariance suffices for a rational
  representative.
* Given a rational representative, membership of another rational
  vector is equivalent to conjugacy over \(K\). The toral parameters
  of the representative are exactly one full Weyl orbit.

Thus the same set construction allows empty rational loci for inner
forms. It does not select rational conjugacy class representatives
inside a stable class.
