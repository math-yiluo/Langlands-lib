# Rational Weyl representatives for the standard Borel

`KPBorelWeylRepresentativeStatement` expresses the decomposition of a rational
Weyl representative of the standard Borel of \(\mathrm{GL}_r\) into a permutation
point followed by a rational Levi point. It also identifies the induced map of
Levis with `kpBorelLeviWeylMap`.

The proof identifies the Levi with the diagonal torus. The conjugation condition
then makes the representative a normalizing point, so
`exists_perm_of_isNormalizingPoint` identifies its torus action. The identical
Levi maps give identical Weyl parameter maps. The rational representative
comparison `IsWeylConjugation.exists_levi_of_weylParameter_eq` gives the
rational Levi factor on the right.

`KPCoverBorelWeylRepresentativeStatement` compares conjugation on the inducing
subgroup and the normalized operators for these two representatives, with the
same compact subgroup. Naturality of the diagonal embedding of the rational
points identifies the lifted right factor as a member of the lifted rational
Levi subgroup. This subgroup belongs to the inducing subgroup, whose elements
commute by the centralizer condition in `IsCoverTorusInducingCharacter`. The
lifted right factor therefore drops out of conjugation on the inducing subgroup.

For sections invariant under the covering parabolic subgroup, the proof uses
`coverIntertwiningRightLeviRepresentative` to compare the normalized operators.
For a fixed rational point, the conjugation condition determines the Levi map
because the Levi embedding is a monomorphism. This identifies the Levi map in
the comparison with the one in the original operator.
