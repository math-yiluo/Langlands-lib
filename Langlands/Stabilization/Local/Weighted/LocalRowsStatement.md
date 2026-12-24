# Character and compact representative criteria

`LocalRowsLaws` gives two consequences of the coordinates in `LocalRows`,
following Mœglin–Waldspurger, vol. 1, II.1.6 and II.1.9.

The trivial Weil class gives the trivial character for a quasi-split inner
triplet. For an arbitrary source Levi and fixed recursion inputs, the linear
extension agrees with the invariant row on geometric distributions.
Agreement of any other linear row \(U\) with this extension on the same
domain, with both Haar lines included, is equivalent to

\[
 U(T)([f]) = J(T)(f)-\sum_{L\subsetneq G} I^L_M(T)(\phi_L(f))
\]

for all geometric \(T\) in measure coordinates and all compact representatives
\(f\). The sum uses the intermediate spaces above \(M\) in `InvariantInputs`.
This criterion combines quotient descent and the Haar coordinate isomorphisms.
It assumes the kernel inclusion of `InvariantInputs`.
