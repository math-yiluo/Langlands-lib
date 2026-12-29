# Permutations and norm twists on the real Weil model

The changes of inducing data in AGIKMS §1.7 require comparing the parameters
of individual GL factors as in §2.5. For a real GL factor the parameter in
`ArchimedeanRealGLWeil` is obtained by choosing coordinates on a sum of
Weil lines and planes. This module derives the effect of two changes on
those matrices.

## Reordering the summands

`realModel_perm` constructs an intertwining linear equivalence by induction
on a list permutation. An adjacent exchange reassociates the product,
exchanges its first two factors, and reassociates back. Transporting the
coordinates of the target along this map reduces `realWeilMatrix_perm`
to the change of basis for a single sum model. By
`IsRealHilbertParameter.perm`, two bounded presentations of the same
Hilbert representation differ by a permutation. Consequently
`IsRealMatrixParameter.unique_up_to_conjugacy` gives a single conjugating
matrix for all elements of the real Weil group.

## Twisting a real GL factor

Write $q_s(g)=\|g\|^s$ for `realWeilPower`, using the complex power of
the positive real Weil norm. On a line, the absolute value of the
abelianization coordinate is this norm before taking its power. On a
plane, the two arguments $z$ and $\bar z$ have equal complex norm
$z\bar z$. The extra character value at $-1$ in the action of the
nonidentity component is unchanged by the twist. In particular $q_s(j)=1$.

For arbitrary complex $s$, `realModel_twist` assembles the line and
plane identities on a sum. Transporting a coordinate map by the inverse
of this equivalence gives matrices $q_s(g)\phi(g)$ in
`realWeilMatrix_twist`. For $\operatorname{Re}s=0$ and an irreducible
unitary Hilbert representation with matrix parameter $\phi$,
`IsRealMatrixParameter.twist` applies the Hilbert comparison in
`ArchimedeanRealGLTwist` and preservation of boundedness. It gives
existence of a parameter for the determinant twist and shows that every
such parameter has the form $q_s(g)a\phi(g)a^{-1}$ with $a$ independent
of $g$.
