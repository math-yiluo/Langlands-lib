# Weil restriction of the units of a finite algebra

Module `Langlands.GroupScheme.FiniteAlgebraUnitsWeilRestriction`.

Let \(L/k\) be a finite field extension and let \(A\) be an \(L\)-algebra
with finite bases over \(k\) and \(L\). The isomorphism
`FiniteAlgebraUnits.weilRestrictionIso` identifies the affine Weil
restriction of the unit group over \(L\) with the unit group over \(k\).
It uses the group schemes attached to the supplied bases.

On a commutative \(k\)-algebra \(T\), the Weil-restricted group has
points in the units of \((L\otimes_k T)\otimes_L A\).
Tensor cancellation and permutation of the factors identify that
algebra with \(T\otimes_k A\), sending
\((l\otimes t)\otimes a\) to \(t\otimes la\). The proof upgrades the
linear tensor equivalence by checking multiplication on pure tensors.
It then checks naturality on pure tensors and extends by additivity.
The represented group homomorphisms induced by the resulting natural
isomorphism and its inverse are mutually inverse.

The construction uses the same tensor cancellation as the transitivity
comparison for the multiplicative group in `AffineWeilInducedTransitivity`.
Here the algebra \(A\) may be noncommutative, which is needed for units of a
central division algebra.
