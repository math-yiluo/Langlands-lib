# Cuspidal classes of the detecting blocks

`datumNormTwists F T s i` twists the $i$th realization in $T$ by the determinant
character associated to $|\cdot|^{s_i}$. The ranks stay fixed.

`datumNormTwists_class_match` starts from the equality of Satake multisets at
almost every finite place. Give each twisted block its presentation from
`CuspidalSpectralPresentation.heckeDeterminantTwist`. Taking Euler polynomials
of the multisets yields equality of Euler polynomials of the two sums away from
a finite set. The finite family assertion of `cuspidalSpectralRigidity` supplies
a bijection of indices identifying the positive rank cuspidal classes.

`exists_datumNormTwists_class_match` applies this argument to
`exists_datum_normPower_spectrum` under higher packet detection. The exponents
come from the same pairing as in that theorem. In particular,
`not_higherPacketDetection_of_length_le_two` excludes higher packet detection
for a supplied datum of length at most two by counting the indices. These
results do not require a spacing hypothesis on the exponents.
