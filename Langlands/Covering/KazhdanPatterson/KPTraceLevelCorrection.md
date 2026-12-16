# Correcting a central character on the lifted integral subgroup

`IsLevelCorrection` describes a locally constant character $\delta$ of the local
extension with values in $\mu_n(F)$. It is trivial where the determinant of
the projection is an $n$th power. On the intersection of the centre with the
lifted level it satisfies $\varepsilon(\delta(z))\Omega(z)=1$. Here $\varepsilon$
is a faithful coefficient character. The purpose is to allow a change of local
coordinates preserving determinant powers when the original covering central
character is ramified on this intersection.

`exists_levelCorrection` assumes a positive rank, $n$ nonzero in the local field,
a primitive $n$th root there, a normalized integral splitting and the torus
formula with a skew pairing whose radical consists of $n$th powers. It requires
$\Omega$ to be trivial on `scalarPowerLift` of scalars in the integral subgroup.
This is the compatibility condition supplied by an unramified linear character.

The proof derives `level_central_power` from the central scalar calculation in
`AmbientCentralCharacterTwist`. A central element of the lifted level in the
determinant power subgroup projects to a scalar $a^n$. Integrality of that
scalar and its inverse gives integrality of $a$ and its inverse. Normalization
of the splitting on diagonals identifies the original element with the scalar
power lift. Thus the inverse of the restricted character is trivial on the
intersection with the determinant power subgroup. This subgroup also contains
all commutators, so `CommutatorTwistModel.exists_extend_character` extends the
inverse character to the extension, trivially on that subgroup. Its values are
$n$th roots of unity since every $n$th power belongs to the subgroup. Counting
roots identifies them uniquely with coefficient values via $\varepsilon$.
Openness of the determinant power subgroup gives local constancy.
