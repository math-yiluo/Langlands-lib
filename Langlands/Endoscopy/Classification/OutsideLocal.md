# Distributions at the additional finite places

In the complementary product in Arthur §7.4 and Mok §8.4, the shifted
origin needs a nonvanishing local factor at each additional finite place.
`OutsideLocalStatement` constructs [local sources](OutsideCharacter.md)
for three choices of distribution. This is a derived result using
[orbital transfer](LateOrbitalTransfer.md). In each case `LocalGroup.outside`
restricts a distribution to tests supported in the identity subgroup. The
level can be any open subgroup and the normalization any nonzero scalar.

* A single admissible irreducible character gives the first source.
* For a bounded key use `PacketTable.outsideOrigin`, the sum of all
  occurrence characters divided by the index of the identity subgroup.
  Assume principal coverage, both point character relations, and the
  orbital matching condition at the Arthur representative.
* For a positive presentation of an enlarged parameter assume those same
  four hypotheses at the bounded residual key. Use the indicated field
  charts, positive parabolic and measure coordinates, a presentation of
  the connected component group, the extension range, the topology
  hypotheses, a residual symmetry and a [compatible parabolic
  symmetry](OutsideSymmetry.md). The external tensor of the inducing
  general linear representations is admissible. `descendedOrigin` takes
  the normalized constant term, applies that tensor's character on the
  first factor, extends the residual test by zero and applies
  `outsideOrigin`. Every [Levi value](OutsideDescent.md) from any inducing
  row for the given presentation equals this distribution on the original
  test. This equality holds before the nonzero scalar is applied.

The index in the packet sum uses the actual point group, including at
residual degree zero. The construction leaves the choice of local
presentations and their compatibility with global transfer open. It
requires no unitarity of the enlarged packet.
