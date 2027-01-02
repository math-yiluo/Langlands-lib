# Genericity from the two direct factors of each selected splitting

`DirectCountsStatement` gives a conditional route to the nonarchimedean
classical case of AGIKMS, Corollary D.1.3, pp. 180–181. It uses the
regular coefficient comparison in Appendix D.3, pp. 183–188. In this
variant, a positive integral sum at each nonidentity component class is
sufficient by [`PositiveComponent`](PositiveComponent.md). The two
factors may therefore be studied using principal transfers alone.

Fix a characteristic zero nonarchimedean local field, a packet table
\(B\), a set \(M\) of keys, `TablePackets` \(X\) over \(M\) and transfers
\(D\) as in [`OrderedTable`](OrderedTable.md). Fix a tempered key
\(x\in M\) and a Whittaker datum \(w\) of its connected group.

* If the connected packet has size one, assume the group is subsingleton
  or require ECR1 and [`TableDetection`](TableDetection.md) at \(x,w\).
* If it has size greater than one, require `DirectFactors`. For each
  nonidentity connected component class at \(w\), choose a connected
  sign whose image in the full quotient agrees with that of the class
  and is nonzero. Require `ProductCondition` and ECR2 for the base packet
  and the chosen ordered endoscopic datum of \(D\). At the base datum
  one can use `DirectTests` for the original transfer. At any datum one
  can instead use a nonzero scalar satisfying `PairingScale` and
  `DirectTests` with the corresponding rescaled choice, as in
  [`OrderedNormalization`](OrderedNormalization.md).

For each such choice `DirectTests` requires both side keys in \(M\),
product representation data and a [`Comparison`](ClassicalComparison.md)
at \(w\). This includes the regular tests and their realization by
matching functions. Each of its two families of Whittaker data must
satisfy `SideCountTests` after transporting the packet along the
parameter equality of that side. Either the side packet is a singleton
on a subsingleton group, or require ECR1 and the common chart and
bounded detection assumptions of [`CountTests`](PrincipalCounts.md)
for that family. These conditions involve no further splittings.

Then `GenericAt` holds at \(x,w\). Exactly one connected packet member
has a nonzero Whittaker functional for \(w\), and its component pairing
is identically one. The statement leaves the construction of the tests
and verification of the character identities as hypotheses.
