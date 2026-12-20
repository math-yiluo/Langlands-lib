# Weights under rational conjugation and Levi inclusion

These are ingredients of the comparison between the [matching sums](MatchingRows.md)
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.1 p. 28, I.2.4 pp. 34–35, I.3.1 pp. 56–57 and I.3.3 p. 60
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The two statements are derived geometric inputs in local characteristic zero.

* `DiscriminantConjugacyStatement` asks for invariance of the square root
  of the absolute [moving determinant](AlgebraicOrbit.md) under rational
  twisted conjugation. Conjugation should identify the two fixed subspaces
  of the differentials and intertwine the induced maps on the quotients.
* `LeviCentralizerStatement` asks for equality of the image of the full
  Levi centralizer with the full ambient centralizer at a common strongly
  regular point. The relevant geometric observation is that the full
  commutative centralizer must centralize the split torus defining the
  twisted Levi, since that torus fixes the point.

## Transport of the weights

`componentIndex_eq_relIndex` identifies the cardinality used in
[Centralizer](Centralizer.md) with the relative subgroup index by inversion
on cosets. An injective homomorphism carrying the neutral and full subgroups
onto the corresponding subgroups preserves this index. The proof uses the
specified equivalence on neutral subgroups and the relative index formula
for images under an injective map.

`Source.index_conj` checks transport of the full stabilizer by the twisted
conjugation identity and uses coherence on the neutral subgroup.
`SourceRestriction.index` uses `LeviCentralizerStatement` and the neutral
measure identification of [SourceRestriction](SourceRestriction.md).
Thus both changes preserve the inverse index in the coefficient.

For the orbital evaluation, `Source.eval_conj` passes to a test representing
the class, applies `OrbitalCharacterStatement` with the equivalence and
measure transport in `Source.Coherent`, and uses `DiscriminantConjugacyStatement`
to identify the two normalization factors. For $q=g^{-1}pg$ in twisted
notation the evaluation at $q$ is the evaluation at $p$ multiplied by
$\omega(g)^{-1}$. This is the reciprocal of the multiplier on the
transfer factor.
