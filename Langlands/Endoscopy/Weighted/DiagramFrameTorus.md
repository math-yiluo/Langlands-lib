# Rational transport of the frame torus

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151 and §5.4, pp. 152–153, the torus in the matching diagram supplies the Lie parameter, and inner twists transport the stable Lie class. The construction here recovers that same torus over the ground field at every rational member of a transported class. This permits split directions of the original torus to be used in the new group.

`Parameter.TorusAt` records a maximal embedding of the original fixed torus $W$ in the rebased neutral group, representing the full Lie centralizer. It also gives a geometric point $v$ such that $v y^{-1}$ belongs to the new neutral group. Its adjoint action carries the original Lie vector to the image of the chosen rational vector $x$, and conjugation by $v$ carries the original torus map to the new one on geometric points.

## Why the torus map descends

For `defect_commutes` let $d$ belong to $I_\eta$ and fix $Z_0$. Write $d=za$ with $z$ central and $a$ in the original neutral subgroup. The center acts trivially on the Lie algebra, hence $a$ fixes $Z_0$. The original stabilizer equation puts $a$ in the image of $W$. Both factors therefore commute with that image.

In `exists_torusAt` a geometric element in the new neutral group takes $x$ to the transported frame vector. Write $d$ for its ambient image and set $v=d^{-1}y$. Since $v=yn$ for an original neutral point $n$, the twist condition implies $(\sigma v)^{-1}v\in I_\eta$. Rationality of $x$ and Galois invariance of $Z_0$ imply that this defect fixes $Z_0$. It follows that conjugation by $v$ and by $\sigma v$ agree on the original torus, for each $\sigma$.

`regularAt` gives a maximal torus representing the centralizer, and `centralizer_range` identifies its geometric point image. `DiagramFrameOrbit.torus_iso` uses smoothness and equality of images to obtain the geometric isomorphism between the two closed tori in the ambient group. The conjugation identity allows `DiagramExistence.exists_iso_of_conj` to descend this isomorphism. Precomposing the centralizer embedding with it gives the required map from $W$ without requiring $v$ to be rational.
