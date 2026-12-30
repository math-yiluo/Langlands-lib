# The wing parabolic, inducing character and Weyl lift

The outer induction in AGIKMS, Theorem 6.5.1, p. 114, has a single
moving twist. `Wing.series` forms this induction on rational points of
a connected reductive group over a nonarchimedean local field. `Wing`
allows any rational parabolic model of the cocharacter `scale e 0 1`.
Such a model is given by `Dynamic.rationalParabolicModel`.

Changing all the diagonal weights to their negatives leaves equality
of weights unchanged. By the comap description in the matrix embedding,
this proves equality of the scheme centralizers on all test objects.
The frame takes the cocharacter to its negative by conjugation. Pulling
back the centralizer along this conjugation and using representability
therefore gives an automorphism `Wing.action` of the algebraic Levi.
`action_comp` verifies its ambient composite.

The split component of the Levi gives a root presentation. Pull the
smooth representation back to the literal subgroup of rational points
and use the given rational character \(\delta\) in one moving slot.
`flag`, `levi_eq` and `radical` identify the three subgroups using the
represented parabolic, centralizer and geometric radical. The exponent
sum has one term, so the twist is
\(\exp(-s\,v(\delta(m))\log q)\), equal to one at zero. `Wing.lift`
uses the representative of the frame, and `lift_coordinates` computes
its inverse Levi map in the coordinates of the original representation.

This construction takes the character and the smooth representation
as arguments. Identifying them with the packet factors and normalizing
the intertwiner require additional data.
