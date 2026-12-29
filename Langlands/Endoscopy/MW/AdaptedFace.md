# An invariant dual cocharacter for the given Levi

`Langlands.Endoscopy.MW.AdaptedFaceStatement` supplies a character of
the pinned maximal torus of $G$ for the construction of the standard
dual Levi in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.1, pp. 52 and 54–55. Under duality this
character is a cocharacter of the dual maximal torus. It gives the
invariance hypotheses that occur in `ChartLeviStatement`.

Let $(P,M)$ be a rational parabolic pair with a rational origin in
its twisted normalizer. Fix adapted pinnings over an algebraic closure
of $F$, with dominant defining cocharacter $\nu$. Choose a second
pinning $d$ of type `GaloisPinningData` for $G$. Its maximal torus and
the inclusion in $G$ must be defined over $F$. The chamber and root
vectors may be chosen over the algebraic closure. Affineness and local finite
type of both reductive groups are explicit hypotheses. The map
`AdaptedPinning.transport` is the based equivalence on absolute root data
induced by the identity of the ambient group with these two pinnings.

There exists a character $x$ dominant for $d$, fixed by every star action
and by the inverse pinned twist. For **every** root $i$ of the adapted
datum, the transported coroot pairs to zero with $x$ precisely when
$i$ pairs to zero with $\nu$. The latter set is the image of the Levi
roots by `AdaptedPinning.image`. The conclusion allows a central
cocharacter, including the case $M=G$.
