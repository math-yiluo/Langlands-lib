# Strongly regular comparison from covers and local Lie equations: proof

The module `Langlands.Endoscopy.Weighted.RegularCoverProof` proves
[RegularCoverStatement](RegularCover.md) as the theorem
`Langlands.Endoscopy.Weighted.Unramified.regularCover`, at the
statement's universes `v w e k a b d s t u z r f`. The proof uses no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The statement is a conditional reduction. Its hypotheses are kept as
they are: cover reduction, the comparison of torus measures, weighted
facet independence, a geometric presentation of every regular generator
and the two local Lie equations `StandardSource` and `PairedSource`. The
proof supplies the remaining hypothesis of
[regular descent](RegularDescent.md), toral orbit closedness, from
[`toralOrbitClosed`](ToralOrbitClosedProof.md), and it computes the
residue characteristic of the extension.

## The residue characteristic of the extension

[`regularDescent`](RegularDescentProof.md) needs a prime \(p\) and an
instance `CharP` for the residue field of the valuation of the extension
\(E\) at \(p\). The statement only gives information on
\(p=\operatorname{ringChar}\) of the residue field of the base field
\(F\). Two private lemmas transfer it.

* `residue_natCast_eq_zero_iff`: for a field \(K\) with a valuative
  relation and \(n\in\mathbb N\), the image of \(n\) in the residue field
  of the integer ring of `valuation K` is zero if and only if
  `valuation K n ≠ 1`. The image of \(n\) is the residue of \(n\) in the
  integer ring; it is zero exactly when \(n\) lies in the maximal ideal,
  that is, when it is a nonunit. An element of the integer ring is a
  unit exactly when its valuation is \(1\)
  (`Valuation.Integers.isUnit_iff_valuation_eq_one`).
* `model_charP`: the residue field of `valuation E` has characteristic
  `ringChar (LocalField.ResidueField U.F)`. A `ModelField` has a common
  integer model `U.R`. It is the integer ring both of the valuation of
  \(F\) (`U.integers`) and of the restriction of the valuation of \(E\)
  along `U.f : F → E` (`U.comap`). So the image of \(n\) in `U.R` is a
  unit for one valuation if and only if it is a unit for the other, and
  the valuation of \(n\) is \(1\) in \(F\) exactly when it is \(1\) in
  \(E\). With the first lemma for \(K=E\) and \(K=F\), a natural number
  vanishes in one residue field exactly when it vanishes in the other.
  This identifies the characteristic.

## The theorem

After introduction of the hypotheses, `model_charP U` provides the
`CharP` instance at \(p\). The first component of
`WaldspurgerGood N p` is the primality of \(p\). For every index \(i\)
and regular generator \(j\), `RegularGeometry.cases_of_models` of
[RegularGeometry](RegularGeometry.md) turns the presentation `G i j`,
together with `toralOrbitClosed`, cover reduction, the torus measures,
\(2<p\), `WaldspurgerGood N p`, weighted facet independence and the two
local equations at \((i,j)\), into one of the three alternatives of
regular descent: support exclusion, cancellation, or a compact
presentation that descends and satisfies both Lie identities.

`regularDescent`, instantiated at the universes of the compact data of
`RegularGeometry` and at the universe `f` of the index type, then gives
the whole conclusion: the identity of the endoscopic and transferred
sums on regular generators, a family of comparisons on distributions
with `RegularData.OnRegular`, and the two evaluation identities on
each regular generator.
