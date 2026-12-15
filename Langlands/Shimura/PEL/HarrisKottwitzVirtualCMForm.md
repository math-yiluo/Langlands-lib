# The translated form on the geometric CM fibre

Let $Z$ be the supplied virtual reference, $M$ its similitude field, and $I$
the diagonal summand. For an equivariant isogeny from a geometric CM fibre
to $I$ in the rational category, `DiagonalIsogeny.translated` composes that
map with the inclusion of $I$ and the left action of a chosen element $a$
of the ambient algebra. This construction allows $a$ to be arbitrary.

`exists_translated_cmFactor` compares the pullback of the reference form
along this composite with the CM average of any initial rational
polarization on the fibre. Under ellipticity, the former is the latter
precomposed with the action of some $c\in M$. The conclusion does not
assert positivity or invertibility of $c$.

The diagonal inclusion intertwines the restricted field action. Since the
left action commutes with the field action, the translated map is still
equivariant. The adjoint relation for the reference therefore pulls back
to the geometric fibre by `rationalPullback_adjoint`. The result
`virtualReferenceConjugation` identifies the restricted involution with
complex conjugation by testing through a complex embedding. Finally the
CM type gives the full degree required for `exists_cmAverage_factor`.
