# Definite coordinates of a Harris unitary coefficient representation

The matrix model is defined for all \(n\in\mathbb N\). For \(n\geq 1\) the
distinguished factor is \(U(n-1,1)\) with maximal compact subgroup
\(U(n-1)\times U(1)\). It is noncompact for \(n\geq 2\). The other factors are
copies of \(U(n)\), and for \(n=0\) the groups are trivial.

`harrisDefiniteFactorInclusion` inserts a unitary matrix into one definite
coordinate of the compact complement and puts the identity in the other
coordinates. It is the inverse of `harrisCompactCoordinates` applied to the
tuple supported at that coordinate. The entrywise tangent of a lifted curve
is the inclusion of its local Lie algebra tangent, with zero elsewhere.
Consequently `IsHarrisUnitaryDifferential.definiteFactor` restricts the
ambient group and Lie algebra differential identity to the definite factor.

For an irreducible complementary coefficient type,
`exists_harrisCompactTensorEquiv` gives an equivariant linear equivalence from
a tensor product of irreducible definite-place representations to the type.
Pulling the type back along `harrisCompactCoordinates` preserves
irreducibility. The tensor presentation then follows from
`Langlands.exists_finiteProductTensorEquiv`.

The decomposition is used for the normalized local character tests in the
proof of Clozel's Proposition 4.11, equations (4.17) and (4.20), in
*Représentations galoisiennes associées aux représentations automorphes
autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73
(1991), pp. 129–130.
