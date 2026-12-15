# Fine inducing data under a change of zero Levi realization

A zero Levi can occur both inside a larger Levi and inside the ambient
group in induction in stages. Suppose a topological group isomorphism
between the two zero Levis preserves their images in the units of the
same real algebra and the two ambient involutions agree.
`ParabolicPair.zeroLeviLieEquivOfToUnitsEquiv` identifies their Lie
algebras as defined by trace orthogonality. It composes the intrinsic
realization maps `zeroLeviLieEquiv` with the Lie equivalence induced by
the matrix identification. It preserves each underlying matrix. Mapping a
compact Cartan by this equivalence proves `isCuspidal_toUnitsEquiv`.

`isFineBasicData_toUnitsEquiv` transports the inducing representation by
precomposition with the inverse isomorphism. The new exponent can be
chosen freely because the predicate only tests the parabolic and the
representation. The two alternatives in the predicate use the following
arguments.

* For discrete series, the compact group identification sends every
  intertwiner for the new action to the same linear map for the old action
  with the compact test representation pulled back. This gives finite
  multiplicities. Pushforward of the Haar measure of the norm-one group
  preserves the square integrability condition. Surjectivity preserves
  irreducibility and the action on the slice remains unitary.
* For fine limits, transport the nondegenerate limit and the distinguished
  summand on the identity component. The trace pairing identifies the two
  coroot vectors by uniqueness, hence the reflection formulas agree.
  A group element realizing a singular root reflection in the new group
  would pull back to one realizing the original reflection, since the
  conjugation equations are equal as matrix equations. This uses all
  components of the zero Levi.

The fine condition is that of Knapp and Zuckerman, *Classification of
Irreducible Tempered Representations of Semisimple Groups*, Part II
(1982), §12, printed p. 473. The change of realization is an internal
comparison for applying the tempered presentation of Clozel and Delorme,
*Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs.
II* (1990), §2.1, printed p. 198, on the full Levi in the setting of
Vogan, *Representations of Real Reductive Lie Groups* (1981), Definition
6.6.13 and Theorem 6.6.14, printed pp. 419–420.
