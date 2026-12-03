# Unitary normalization of Clozel's scalar character

`clozelUnitaryScalarCharacterOnPoints` divides a scalar Hecke character by its positive norm. The resulting character has norm one, remains trivial on principal scalars, and agrees with the original character wherever it already had norm one.

For real component \(t\mapsto t^e\), its value on the intrinsic positive real subgroup of the scalar torus is one. Evaluating the identity character of the multiplicative group identifies each point in this subgroup with a positive real idele, on which the original value is positive.

The actual multiplier defines `clozelMultiplierNormTwist`, the positive character \(g\mapsto|\nu(g)|^{e/2}\). The product formula makes it trivial on principal similitudes, and the multiplier-one equation makes it trivial on the unitary group. The multiplier of a scalar is its square, so the restriction of the norm twist to scalar points is \(|s|^e\). If the original Hecke character has norm \(|s|^e\), multiplying the unitary scalar character by this restriction restores the original scalar character. This is the normalization for the odd-parity modification of Clozel's Lemma 5.6 in *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §5.3, printed pp. 143–144.
