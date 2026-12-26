# The boundary from reversing root representatives

Consider the geometric or dual word correction in the signed model for
Mœglin–Waldspurger I.6.3(13). At a direction with value $z$ and
argument function $f$, write $d$ for the quotient of the two sign labels.
The scalar relation is $f(z)d/f(z^{-1})=z$. Assume equivariance of the
functions and invariance of the root evaluations of the point under the
action on the point torus.

`Coordinates.change_corrected` computes the image of `correctedFill` by
the change of positive representatives. Multiply this image by the
boundary of `changeShift` in the new coordinates. Its torus component
is the old coroot product of $f(z^{-1})$ on the changed directions.
Its auxiliary component is $z^{-1}$ on those directions and one elsewhere.
This restores the auxiliary point to one. The resulting pair equals the
new corrected pair with the original cochain multiplied by `wordChange`.

The residual factor uses the original coroots. When only the preimage
changes and the old sign is positive the label is $d$. When only the
output changes and the old sign is negative it is $d^{-1}$. All other
labels are one. The proof checks the eight scalar cases, then reindexes
the transported coroot product by the inverse permutation. Equivariance
of the coordinate change on points gives the auxiliary cochain equation.

`SignedAction.Words.change_fill` specializes the identity to an input
built from the word ratio. Here the point law and the vanishing of roots
on differentials supply invariance of the evaluations. The identity
compares representatives algebraically and requires no regularity claim
for arbitrary reoriented cochains.
