# Vanishing on a pointed stratum with trivial deck groups

This is an auxiliary application of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 5.6.1 (printed p. 100), to the vanishing in
Lemma 5.6.4 (printed p. 101). The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

`PointedTopDefect.trivialDeck` keeps the splitting cover $P$ and takes
both abstract groups to be the one-element group. The deck transformation
is the identity on $P$, and the coordinate map selects the unit section of
$W_s$ over $P$. The relative group scheme action on the cameral family is
unchanged. We also keep the lattice $L$ and let the one-element semidirect
product act trivially on it.

`PointedTopDefect.trivial_defect` applies when the pointed stratum with
label $i$ contains a rational point $z$ whose image under the forgetful
map $f$ has smooth cameral fibre. Applying
`deltaConstantOnStrata` to the trivial groups gives extension invariance and
a common defect $d$ at the forgetful images of all points of this stratum.
The product of the two group orders is $1$, so the order hypothesis holds in
every characteristic.

Evaluate $d$ at the image of $z$. Since the ground field is algebraically
closed, `deltaAtPoint_closedPoint` and extension invariance identify this
value with the defect computed directly at the geometric point $f\circ z$.
The theorem `cameralDeltaVanishesAtSmoothFibre` makes this value zero.
Thus the common defect vanishes even at the nonclosed points of the
stratum. The argument applies to any label for which such a point is supplied.
