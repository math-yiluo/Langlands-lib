# Matching the local factors of the restricted comparison

`LateOrbitalTransferStatement` gives a sufficient orbital condition for the
local transfer part of the product identities in Arthur §7.4,
(7.4.7)–(7.4.16), and Mok §8.4, (8.4.1)–(8.4.10). The formulation
uses the ordered endoscopic tests of `PacketTable.Transfers`.

For a representative acting on the identity component, `OrbitalMatch`
requires an ordered system of orbital rows with three properties.

* On supported tests the orbital equations for pure product tests agree
  with the specified matching relation (`Realizes`).
* The orbital matrices satisfy `GridSpan`, the generation condition by
  rectangular or exchange blocks of `OrderedImage`.
* Each identity-supported test has a smooth transfer in the linear span
  of connected product tests, matching on those rows.

The first conclusion `MatchedSum` expresses the source test itself as a
finite sum of identity-supported tests, each matched by a pure pair of
factor tests. At the Arthur element this implies `ArthurSpan`, so the
same decomposition works simultaneously on every irreducible trace.
For even orthogonal groups only the representatives in the determinant
kernel are used.

The last conclusion assumes `OrbitalMatches` at the distinguished and
auxiliary places, meaning the orbital condition for every allowed
representative there. It gives `TransferProduct` with scale one for any
tuple of tests. This is a construction of the local terms. It does not
assert the orbital hypotheses or identify stable global evaluations
with these products.
