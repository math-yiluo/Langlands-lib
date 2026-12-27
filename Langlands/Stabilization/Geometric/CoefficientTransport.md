# Comparing auxiliary choices in the geometric recursion

`CoefficientTransportStatement` is a consequence of the construction in
James Arthur, *A stable trace formula I. General expansions*, §7,
pp. 90–97, (7.1)–(7.6). On p. 93 the restriction to the stable subset
is attached to the quasi-split group up to weak isomorphism. The
transfer normalization used there refers to Corollary 4.4, pp. 60–61.
The statement here isolates what the recursion preserves once the
invariant and transfer data have been identified. It also allows a
change of normalization of the individual extended basis vectors.

## Inputs

Take two coefficient systems over the same number field. Use
`CoefficientSystem.Inputs` in each, including local finiteness of the
invariant coefficients, elliptic support and bounded preimages. Require
the matching laws for both systems and `NormalizedTests` in the first
system for separation on the full test space.

* `GeometricSetting.Transport` compares two settings with the same
  places and quasi-split status. It sends tests to tests and identifies
  the semisimple parts by a bijection under which locally finite sets
  pull back to locally finite sets. On each part `pull` is composition
  with the test map. Under this pullback the second extended basis
  vector corresponding to $d$ becomes $s_d$ times the first one, for a
  specified nonzero scalar $s_d$. The bijection preserves membership in
  the stable subset and admissibility in both directions.
* `CompatibleChoices` imposes conditions at each related pair of settings
  with its specified transport. The invariant distributions agree under
  pullback on each part, separately in each range. The proper elliptic
  representatives correspond bijectively with equal weights. For each
  representative the two smaller settings are again related, with a
  transport under which corresponding source tests admit matching
  auxiliary tests that agree modulo the second stable kernel. This
  last requirement concerns tests before any recursive coefficients
  are used. It permits different auxiliaries for the two systems.

The relation need only contain the comparisons of interest and their
descendants. Existence of the auxiliary choices of Lemma 7.1 and the
identifications of the inputs, including the compatibility of the
test transfers, are external. In particular the assertion does not
construct transport from a weak isomorphism.

## Conclusions

For any solutions of the two recursions the proper sums agree on
every corresponding part under pullback. The residual coordinates
satisfy $b_d=s_d b'_{d'}$ on the full extended basis, hence also on
its stable subset. Here the residual gives the stable coefficients
when the group is quasi-split. The endoscopic distributions also
agree on each part. These statements hold in both the orbital and
elliptic ranges. At a common source with identity transport the two
families of endoscopic coordinates coincide, as do the residual
coordinates. The comparison uses no smaller-group instance of Global
Theorem 1 or 1′.
