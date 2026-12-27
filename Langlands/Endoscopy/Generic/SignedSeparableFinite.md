# Finitely many signed orbits in a separable fiber

`SignedSeparableFiniteStatement` concerns a finite extension $E/F$ of a characteristic zero nonarchimedean local field, with an involutive $F$-algebra automorphism of $E$ allowing the identity. Suppose $H$ acts on a set $T$ and maps to $\mathrm{GL}_n(E)$ through a homomorphism whose image contains the fixed group of the signed twist. An injection $i$ identifies the action with matrix conjugation, and all its values are skew for the signed adjoint.

For each $v\in T$ with separable characteristic polynomial of $i(v)$, there are only finitely many distinct $H$-orbits through the points $y$ with that same characteristic polynomial. The assertion counts orbits as sets. It places no bound on the number of points in one orbit.

This is a finiteness input for choosing rows in `SignedSeparableSlicesStatement`. Its origin is the square class argument for a regular centralizer. The separable centralizer algebra is étale, and its self-adjoint elements form a finite reduced algebra over $F$. Square classes of units in that algebra suffice to distinguish orbits after choosing conjugators. This is related to the regular unitary calculation in `BaseChange.Unitary.RegularUnitClasses`.
