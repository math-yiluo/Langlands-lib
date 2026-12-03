# Rigidity of normalized cuspidal inducing data and their exponents

`Langlands.Global.NormalizedCuspidalInducingDataRigidityStatement` gives
the permutation assertion of Getz–Hahn Theorem 10.7.2. The two finite
families consist of cuspidal operator realizations over a number field
\(F\). Each realization is trivial on its positive split centre. In the
two families the block ranks sum to the same positive rank. Each member
has a complex exponent \(z\), with determinant twist
\(\lvert\det\rvert_{\mathbb A_F}^{z}\) implemented by
`HeckeCharacter.normPower`.
[Determinant norm-power normalization](CuspidalNormPowerTwist.md)

The local components are read from spectral presentations of the twisted
realizations. Given a presentation of an original realization, its
`heckeDeterminantTwist` supplies such a presentation.
`heckeDeterminantTwistLocalComponentEquiv` identifies its component
at \(v\) with the original component twisted by the local determinant
character. In the block determinant coordinates of (10.1), these
characters give \(\exp\langle H_M,\lambda\rangle\) with
\(\lambda=(z_i)_i\).
[Twisting a spectral presentation](../../Automorphic/HeckeTwist/CuspidalSpectralTwist.md)

The local components are irreducible and admissible at every finite
place. Outside a common finite set of finite places the two families
have spherical components and the two normalized standard block
inductions have a common irreducible admissible spherical subquotient.
These are the local tests of `CuspidalInducingDataRigidityStatement`
applied to the shifted data. The infinite places are implicit in the
source's exceptional set. The Lean hypothesis ranges over finite places.
[Full-class rigidity and local conventions](CuspidalInducingDataRigidityStatement.md)

The conclusion is a bijection of the two finite index sets. For each
matched pair, the exponents agree and the original realizations have
equal `PositiveRankCuspidalClass` classes. This equality includes the
rank and the isomorphism class of the full operator realization.
Jacquet–Shalika compares the full shifted classes arising from the
normalized local induction. The split-centre normalization allows the
shifted class to determine its exponent and its original class
individually.

Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 10.7.2, printed p. 287 (PDF p. 299), gives this permutation of
normalized data and exponents. Equation (10.1) and the local factor
description are on printed pp. 270–271 (PDF pp. 282–283). The passage preceding Theorem 10.7.5,
printed p. 288 (PDF p. 300), writes the full class as a determinant
norm-power twist of the class on the split-centre quotient. The
registered source is `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
Jacquet–Shalika, *On Euler products and the classification of automorphic
representations II* (1981), compares associate pairs on printed pp.
808–809 (PDF pp. 33–34), Theorem (4.4). The registered source is
`jacquet-shalika-1981-euler-ii`,
SHA-256 `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
