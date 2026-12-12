# Eventually zero Witt covectors

`WittCovector.EventuallyZero` is the direct limit of the
truncated Witt modules under the injective Verschiebung
maps. The inputs are a perfect field \(k\) of
characteristic \(p\) and a commutative \(k\)-algebra of
characteristic \(p\). The length-\(n+1\) stage uses scalar
multiplication by the \(n\)th inverse Frobenius twist of a
Witt scalar of \(k\).

The Witt projection formula makes zero padding linear for
these scalar actions. The directed system therefore gives
a \(W(k)\)-module with injective stage maps.
`coeffEquiv` identifies its underlying type with the
sequences that are zero sufficiently far to the left.
Index \(i\) of the sequence denotes entry \(-i\), counted
from the last Witt coordinate in a representative.

These are the covectors obtained from finite Witt lengths
in the Dieudonné construction. See Fontaine, *Groupes
p-divisibles sur les corps locaux*, Chapter II, §§1.4–1.6
and 2, pp. 73–85. [Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
