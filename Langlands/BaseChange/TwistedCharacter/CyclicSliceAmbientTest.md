# Restricting ambient tests near a cyclic norm parameter

`cyclicNormSliceParameter` assigns to a normalized slice point \(z\) the
characteristic coefficients over the base field of the cyclic norm of
\(z\delta\). Right translation by \(\delta\) intertwines conjugation twisted by
the adjoint automorphism at \(\delta\) with conjugation twisted by the coefficient
automorphism. Consequently the parameter is constant on normalized twisted
orbits.

`exists_cyclicSliceTestRestriction` is over a nontrivially normed, proper,
totally disconnected field \(K\) of characteristic zero and a cyclic
coefficient field \(E/K\) with its Hausdorff topological-ring module topology.
The cyclic norm of \(\delta\) must act semisimply on \(E^n\). On any open
twisted-invariant subset containing the normalized identity, the theorem
constructs a Schwartz–Bruhat test and a clopen neighborhood of the norm
parameter at \(\delta\). The extension by zero of this test agrees with the
translated ambient test along every twisted orbit in that parameter
neighborhood. The proof translates the open subset, uses
`normCoefficients_fiber_subset_of_open_twistedInvariant` to put the central
fiber inside it, and applies `SchwartzBruhat.exists_testRestrictionNear`.

The saturation lemmas apply to a finite-dimensional normed algebra over a
nontrivially normed proper field, with an algebra automorphism \(\alpha\)
and a slice \(V\) contained in `adjointConjugationDomain α`. Multiplying
the conjugating variable on the left by the inverse of a group element
proves invariance of the saturation. The identity conjugator and the zero
slice point give the identity in the saturation whenever zero lies in \(V\).
