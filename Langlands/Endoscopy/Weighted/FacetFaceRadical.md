# Unipotent invariance of the face weight

Waldspurger, *Endoscopie et changement de caractéristique*
(Ann. Inst. Fourier **59**, 2009), §5.4, p. 1792, removes the radical variable
$u$ from $v_M^Q(lux)$. This module proves that step for the actual Arthur
hull volume, including the shift by the Levi orbit variable.

`Inherited.Parabolic.faceVertices` projects the negatives of the chamber
heights at $g$ to the relative space of $M$ in $L$, where $Q$ has Levi
$L$. The family uses precisely the parabolics $P$ with Levi $M$ contained
in $Q$. `faceWeight_eq_hull` identifies its hull volume with `faceWeight`
by translation invariance. This removes the common reference vertex used
in the quotient formula. Its index need not belong to this family.

For a homomorphism from a unipotent group to $P$, a point of the source
can be multiplied into the parabolic factor in an Iwasawa decomposition.
Every rational character pulled back along the Levi retraction and this
homomorphism vanishes. Thus the valuation height is unchanged, as proved
in `LocalParabolic.height_unipotent_map_mul`.

The Levi splitting of $Q$ gives a geometric unipotent radical. Uniqueness
of the image of the ground field radical identifies its image with that
of the chosen radical. By `range_normalUnipotent_le_nestedParabolic` this
image lies in each $P$ above. Factoring the radical map through $P$ proves
`LocalParabolic.height_nested_radical_mul`, and hence invariance of every
vertex and of the hull.

Finally, `levi_mul_unipotent` uses normality in $Q$ to write $lu=u'l$.
Applying hull invariance on representatives proves `weight_unipotent_mul`
on the Levi quotient whenever the stabilizer lies in the indicated image
of $M$. This is the weight hypothesis of `RadicalMeasure.integral_eq_slice`.
