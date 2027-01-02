# Genericity from direct factorizations with finite principal tests

`DirectCorollaryStatement` is a conditional nonarchimedean version of
AGIKMS, Corollary D.1.3, pp. 180–181. The comparison follows Appendix
D.3, pp. 183–188, with the positive count criterion of
[`DirectCounts`](DirectCounts.md). The principal tests may use finite
lists of representatives chosen independently of the indexing of the
regular comparison.

Fix a characteristic zero nonarchimedean local field, a packet table
\(B\), a set \(M\) of keys with `TablePackets` \(X\) and a system of
transfers \(D\). Fix a tempered key \(x\in M\) and a Whittaker datum
\(w\) on its connected packet group. For a singleton connected packet,
require that group to be subsingleton or assume ECR1 at \(x\) and
[`TableDetection`](TableDetection.md) at \(w\).

For a larger connected packet the hypotheses are `ProperIdentities`
and `ProperTests`. Both range over every connected sign whose image
in the full quotient is nonzero.

* The identities are ECR2 at the original base packet with the chosen
  endoscopic datum, and ECR1 on the positive and negative factor keys.
* The tests require `ProductCondition` and `RepresentativeTests`.
  The latter uses either the original choice at the base datum or the
  rescaled choice with a unit satisfying `PairingScale`, as in
  [`OrderedNormalization`](OrderedNormalization.md). It requires
  membership of both keys in \(M\), the product representation data and
  a `Comparison` for the split at \(w\).
* For each of the two families of data of this comparison,
  `SideRepresentatives` uses the parameter equality to return to the
  side key. A singleton on a subsingleton group suffices. Otherwise
  require [`CountTests`](PrincipalCounts.md) on a finite list, with
  each datum of that family [conjugate](WhittakerConjugacy.md) to some
  entry. The two lists may have different lengths. Neither list needs
  to exhaust the Whittaker data outside the relevant family.

Then \(w\) has a unique generic connected packet member and the pairing
of that member at \(w\) is identically one. The construction of the tests
is a separate hypothesis. No genericity or character identity for a
further splitting of either factor is required.
