# A map above one of the projections

`branch` assumes `Rigidity` and `PinnedExtension`. Its input is a pullback
of z-extensions with one prescribed lift, a common inclusion, and a central
projection killing that inclusion. The output records the map over the Weil
group and the conjugations needed for the torus and section formulas.

The projection is a z-extension by `projectionExtension`. Choose the source
splitting from the prescribed lift's central projection. Use `PinnedExtension`
to obtain the dual inclusion and a conjugator `w` for the target section.
By `align_matrix`, conjugating this inclusion by `v` makes the composite agree
with the common inclusion on the entire original dual group.

The resulting target section is conjugated by `v * w`. Factor this product
as a central element times a point `d` of the common inclusion. The central
element commutes both with an aligned image and with the image after the
source action. The group calculation `adjust` therefore allows conjugation
of the section by `d` alone. Since the projection kills `d`, `turn_normalized`
gives normalization of this section.

The resulting equivariance defines a `SectionMap`. Its extension is
continuous and injective, lies over the Weil group, and agrees with the
common inclusion by the identity-fibre formula. The same formula gives the
torus condition in any model displaying the conjugation by `v` at the
chosen torus. The section formula gives `SplitMap` whenever the section
conjugated by `d` splits the model and the central projection is unchanged.
