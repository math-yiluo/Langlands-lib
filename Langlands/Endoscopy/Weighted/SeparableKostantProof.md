# Lifting along the orbit map of the section

`separableKostant` proves [the separably closed orbit statement](SeparableKostant.md).

First pull a smooth surjection back to a point over the separably closed
field $k$. Surjectivity gives a point of the underlying space of the
fibre. By `hasDenseRationalPoints_of_smooth_of_isSepClosed`, the whole
fibre, as a nonempty open of itself, contains the image of a $k$-point.
Composing with the other projection gives a lift of the specified point.

Use `Ngo.kostantSection` to choose $\epsilon$ for the given $\chi$.
The discriminant test `regularSemisimple_toral_iff` at the identity and
`Ngo.lieRegularSemisimpleProof` put $H$ in the regular open. By
`Ngo.regularOrbit` the map $(g,a)\mapsto\operatorname{Ad}(g)\epsilon(a)$
to that open is a smooth surjection. The lift just constructed supplies
$(g,a)$ over $k$. Invariance of $\chi$ and the section identity give
$a=\chi(H)$. Thus the inverse of $g$ carries $H$ to the vector $Y$
represented by $\epsilon(\chi(H))$. The retraction description of the
slice shows both membership of $Y$ and equality with any other slice
point of that characteristic.
