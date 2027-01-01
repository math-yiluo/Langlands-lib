# Matrix chambers for the projected mixed source

The comparison at the change of keys in [AGIKMS §7.6, case (c)](https://arxiv.org/abs/2410.13504v3)
uses the principal transfer for a mixed source. `MixedMatrixRaysStatement`
is an internal sufficient condition for the support and level hypothesis
[MixedSourceLevis.RationalRays](MixedSourceGeometry.md). It adapts the
[matrix chamber criterion](../Classification/LocalPrincipalMatrixRays.md)
to `GLTransport` between arbitrary keys. In particular it requires no
temperedness of the input representation.

Take the rational norm datum over a nonarchimedean local field of characteristic
zero and second countable ambient groups as in `RationalRays`. Fix the orbit
charts, component-zero cuts with a relabelling, and a twisted Levi chart for
each reflection-stable cut. For each such cut `MixedSourceLevis.MatrixRays`
requires the following data before the test functions are chosen.

* `CutLevi.MatrixRay` uses the target identification of this transport. The
  twist is involutive, preserves the opposite radical and positive principal
  levels in matrix coordinates, and fixes a central block scalar with strictly
  increasing valuations. `MatrixPowers` describes the twisted chambers.
* For each Weyl index of the cut, `Ordinary.MatrixRay` models the ordinary
  descent of the corresponding label by fixed blocks with a central scalar
  and matrix chambers. The indices are the lifted elements of the Weyl set,
  so there is no ordinary test to supply when this set is empty.
* For all sufficiently large powers the chambers satisfy `PinnedChambers`.
  On each pair the measured comparison `CentralRay` holds with a fixed
  scalar for that index.

The statement asks for levels with compact Levi preimages for every tuple of
Levi tests, and joint `OnRay`, chamber and measured comparisons at all
sufficiently large powers. It makes no assertion that these matrix or
measure data can be constructed from a packet table alone.

`MixedImageFamily.AtKeys.ofMatrix` proves the application conditional on
this statement. For each `RowPair` it takes the transport chosen by the
charted key change at the source and applies the criterion to the supplied
cut family. This gives exactly the geometric input of
[AtKeys.charts](MixedImageFamily.md) with unchanged orbit charts,
component action, symmetry and reverse matching. The forward cover and
ambient involution premises of that constructor retain their marked scope.
