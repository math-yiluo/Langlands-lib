# Coordinates for the difference on a regular signed class

Let $E/F$ be a finite extension in characteristic zero, $\sigma$ an
involutive $F$-automorphism of $E$ and $\theta$ the associated signed
twist on $\mathrm{GL}_n(E)$. Assume the characteristic polynomial of
$y\theta(y)$ is separable.

`SignedTorusCoordinatesStatement` supplies a single `LieQuotient` over
$F$ for all $p^{-1}y\theta(p)$. For the signed tangent action $A$ at
any such representative, this means that the supplied matrix represents
$A-1$ on

$$M_n(E)/\ker(1-A^2)$$

in suitable coordinates, in the sense of
[FullTorusMatrix](FullTorusDiscriminant.md). Its determinant is nonzero
and is the same for every admissible choice of coordinates at any of
these representatives. The coordinates themselves may vary with $p$.

This is an internal construction of the source Lie quotient in the
[absolute factor](SignedFactorWeights.md). By the
[square formula](SignedTorusRank.md), the denominator is the commutant
of the twisted norm at the representative. Separability rules out a
nonzero commutator in this commutant, which accounts for the regularity
of the difference on the quotient. The construction does not require a
choice of exponential chart or a splitting field.
