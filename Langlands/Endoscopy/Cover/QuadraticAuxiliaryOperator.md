# Equality of elliptic auxiliary transfer operators

Fix a nonsplit quadratic extension $E/F$ over the reals or a p-adic field,
and Borel Haar measures on the group and on the norm-one torus. For each
choice of pinning parameter, nontrivial additive character and continuous
relative auxiliary cocycle, `realAuxiliaryOperator` or
`padicAuxiliaryOperator` first transfers to the corresponding twisted
auxiliary test space and then takes the underlying function on $E^\times$.
This common target lets us compare values even when the two twists differ.
The source is the space of smooth compactly supported group tests in the
real case and the group Schwartz–Bruhat space in the p-adic case.

For two choices over the same extension and measures, the following
conditions are equivalent.

* The two operators agree on every group test.
* They agree on all group tests having the regular stable elliptic integrals
  and regular split orbital integrals of a given group test $f_0$.
* The two functions `scaledAuxiliaryTwist` agree. Equivalently, the first
  coordinate characters on $E^\times$ agree and the two products
  $\kappa(t)L$ agree, with $\kappa$ the norm sign, $t$ the pinning
  parameter and $L$ the local lambda factor.

For the second condition the starting test $f_0$ is arbitrary.
`realAuxiliaryOperator_fixed_iff` and `padicAuxiliaryOperator_fixed_iff`
use the single test from `QuadraticAuxiliaryTest`, specializing the p-adic
family to a singleton. Equality on this test recovers the scaled twists.
In the other direction, cross multiplication of ordinary transfers shows
that equality of the two nonzero normalization scalars forces equality
of ordinary transfers. Pullback and multiplication by the same inverse
character give equality of auxiliary values. Taking $f_0=0$ proves the
necessity in the unrestricted criteria.

If both relative groups use non-norm parameters, the two
`_iff_whittaker` theorems identify operator equality with equality of
`auxiliaryWhittaker` on all pairs. Each side may use its own continuous
χ-data and a-data parameter. With the same non-norm parameter, rescale
the additive character by $c$ and the pinning by $k$ and allow the
auxiliary cocycle to change. The two `_scale_iff` theorems give the exact
criterion for the operator to remain unchanged. The ratio $k/c$ must be
a norm and the two auxiliary embeddings must be conjugate by a point
of the dual induced torus. The proof combines `realLambda_scale` or
`padicLambda_scale` with `auxiliaryWhittaker_scale_iff`.

These operator criteria are consequences of the elliptic transfer image
and normalization calculations. Their factor conventions come from
Langlands–Shelstad, *On the definition of transfer factors*, §§1.1 and
3.5, and Kaletha, *Covers of reductive groups and functoriality*, §4.5,
Proposition 4.5.1 and Remark 4.5.2.
