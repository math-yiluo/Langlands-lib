# From line frames to the zero ideal

A `LineFrameSection` prescribes functions on tests carrying frames of a line
bundle $D$. Its transformation rule has weight $n$. This module constructs a
section of the pullback of $D^{\otimes n}$ and computes its zero ideal on each
formal disc.

First apply the inverse of the power frame to the function on each framed test.
The formula `LineFrame.power_restrict` and the pullback adjunction show that
restricting these sections respects the pulled-back frame. The formula
`LineFrame.power_ratio` computes the new coefficient after an arbitrary change
of frame. Together with the weight rule this proves `expanded_natural` even
when the frame on the smaller test is chosen independently.

The frame torsor is affine, flat and surjective. A lift of a test to this
torsor is equivalent to a frame by `GmFrame.frameEquiv`, `toTriv` and `ofTriv`.
Thus `GradeDescent.Cocycle.glue_sections` applies to the expanded sections.
The resulting `exists_section` recovers the prescribed function in every frame.

Regard the descended section as a morphism from the structure sheaf. Its zero
ideal pulls back to the zero ideal of the pulled-back morphism. On an affine
test the source has the free generator obtained by pulling back one, and the
target has the free generator corresponding to one in the given frame.
`Scheme.Modules.Hom.ideal_zeroLocus` then gives the principal ideal of the
coefficient. `exists_zero_ideal` applies this calculation to the entire affine
disc and takes its global sections in the power series ring.
