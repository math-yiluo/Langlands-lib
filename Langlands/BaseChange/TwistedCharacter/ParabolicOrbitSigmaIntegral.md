# Entrywise covariance of the parabolic orbit integral

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data and the module topology over a field \(F\) with a topology.
Fix an \(F\)-algebra automorphism \(\sigma\) of \(E\) with \(\sigma^d=1\)
for \(d>0\). In \(\mathrm{GL}_n(E)\), fix any two standard block shapes
and a permutation representative of a parabolic orbit. For a smooth
complex source Levi representation \(S\) with an isomorphism \(A\) to
its entrywise pullback, consider the actual compact orbit representation
with the source half modulus in its coefficient.

`ParabolicOrbitIntegralSigmaCovariance` concerns the compact integral
comparison on the class of a compact orbit section \(f\), for the
supplied compatible measures on the actual nested intersection and its
kernel. Evaluate the comparison on the transform of \(f\) at
\(\sigma(l)\), for any point \(l\) of the target Levi. This equals the
comparison on \(f\) at \(l\), followed by the linear map on nested
intersection coinvariants induced by \(A\). The two field universes and
the source carrier universe are independent.

The fixed permutation representative makes the map to the source Levi
equivariant. Invariance of the source half modulus allows the same
coefficient isomorphism after the half-modulus twist. Compact induction
with this isomorphism, followed by inverse precomposition, gives the
section transform \(g\mapsto A f(\sigma^{-1}g)\). Restriction to the
nested intersection then gives the map \([a]\mapsto [A a]\), since the
relations for the original coefficient go to relations indexed by the
transformed intersection elements.

The actual Levi section commutes with entrywise action. The inverse
quotient action preserves the supplied measure by periodicity. The
compact stages covariance theorem with these data proves the evaluation
identity. The coefficient equivalence from the generic stages model to
the actual Haar-ratio coefficient is the identity on the underlying
quotient, so it leaves this evaluation unchanged.

This is the fixed-orbit integral calculation for the action on the
Jacquet filtration in Rogawski, *Trace Paley–Wiener theorem in the twisted
case* (1988), §3 (printed p. 218) and proof of Lemma 8.1 (printed p. 222).
It is an evaluation identity for the compact orbit model; it does not
identify a full Jacquet filtration with a sum of orbit representations.
