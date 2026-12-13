# Tensor coordinates for Witt covectors

For a basis \(b\) of a field extension \(K/k\) and a commutative
\(k\)-algebra \(A\), `Expansion.coord` extracts the coefficient in \(A\)
of a tensor in \(K\otimes_k A\). It uses the base change of \(b\) after
interchanging the factors. The coefficients have finite support and
reconstruct the tensor on every sufficiently large finite set. For the
extension of an ideal \(I\subset A\), every coefficient lies in \(I\).
Indeed, induct on the span of the images of elements of \(I\), keeping
the assertion true after multiplication by any tensor. On a generator
it suffices by additivity to consider multiplication by a pure tensor.

Suppose both fields are perfect of characteristic \(p\). An automorphism
of each field commuting with the structure map transports a basis to a
basis. Apply the inverse automorphism to test linear independence, and
apply the forward automorphism to a basis expansion to prove spanning.
`twistedBasis` identifies the inverse Frobenius twists of the basis with
the zeroth coefficients of the corresponding twists of its Teichmüller
lifts, by induction using the characteristic-\(p\) Witt Frobenius formula.

When the tensor algebra has characteristic \(p\), `coord_nilpotent` uses
the forward twist. Raise a finite expansion of a nilpotent tensor to a
large enough \(p\)-power to obtain zero. The same powers of the coefficients
are then the coordinates of zero in the twisted basis, hence vanish.

These are internal linear algebra lemmas for expanding full covectors.
The underlying covector operations are those of Fontaine, *Groupes
p-divisibles sur les corps locaux*, Chapter II, §1.5, Proposition 1.1,
printed pp. 74–75.
