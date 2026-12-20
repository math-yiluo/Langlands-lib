# Rational simple root vectors on a prescribed chamber

In Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, p. 153, the Borel pair \((B^*,T^*)\) in the connected centralizer is
completed to a pinning defined over \(F\). The choice of pair matters
because the Borel lies in a prescribed parabolic and the torus was chosen
using the hyperspecial point.

`DiagramRationalPinningStatement` isolates this completion step over any
field \(F\) of characteristic zero with algebraic closure \(K\). Let \(D\)
be an affine group scheme locally of finite type over \(F\), with
`GaloisPinningData` \(d\) over \(K\). The hypothesis equates the action on
the root datum induced by Galois with the underlying action of the star
action. Thus the given base is Galois stable.

The conclusion replaces only the `RootPinning` field of \(d\), preserving
the torus, its inclusion, the root datum and the base. `DiagramRationalVectors`
requires that for every \(\sigma\in\operatorname{Aut}(K/F)\) and simple
root \(a\) there is a simple root \(b\) with
\[
  \sigma(a)=b,\qquad \sigma(X_a)=X_b.
\]
The first action is on characters and the second is the semilinear action
on the Lie algebra after base change. This allows nontrivial permutations
of the simple roots. The module states the assertion without proving it.
