# Whittaker lattices in compatible charts

This is a change of coordinates for the regular coefficient calculation
used in AGIKMS, Appendix D, §D.4. It allows a Whittaker filtration constructed
in a matrix group to supply `WhittakerLattices` in the coordinates of the
original character germ.

Suppose a topological group isomorphism and an equivariant continuous
linear equivalence identify the groups and the two Lie algebra spaces.
The group map identifies the Whittaker subgroups and characters. The
linear map preserves the symmetric nondegenerate forms and the distribution
in the sense of pullback of tests. Both group and additive measures push
forward exactly. The charts need agree under these maps only near zero.

If `WhittakerLattices` holds on the target at the image of the chosen
point, it holds on the source at the original point for the same dimension
and additive character. This includes approximation of the Whittaker
character by compact types, stability with its triple convolution identity,
a shrinking family of dual cells with an orbit patch, and the eventual
common phase for the conjugated compact tests.
