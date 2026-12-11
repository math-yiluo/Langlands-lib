# Equivariant sections for surjections of normalized inductions

`inducedSectionEquivariantRightInverse` starts with a continuous
surjection of smooth normalized sections from a minimal induction to
a zero-parameter induction. It assumes that the inducing maps are
isometric, the source inducing space is Hilbert, and the surjection
commutes with left translation by the lifted maximal compact.

At parameter zero the normalized section space is linearly and
topologically identified with the compact picture. Twisting the
minimal source to its specified parameter gives a continuous
surjection from the common compact picture to the source sections.
Since the twist leaves compact values fixed, injectivity of compact
restriction gives equivariance of the resulting map.

Transporting the given surjection to the common compact pictures
allows `inducedFamilyCompactEquivariantRightInverse` to split it.
Pulling the splitting back to smooth sections gives the continuous
section and the compact equivariance needed for lifting translated
restrictions in induction in stages.
