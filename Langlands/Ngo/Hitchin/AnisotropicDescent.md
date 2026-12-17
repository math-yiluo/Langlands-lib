# Descent of the anisotropic locus

`AnisotropicDescentStatement` formalizes the passage from the geometric
Picard descriptions to the open in the first paragraph of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §6.1, p. 104.
The ingredients are the invariant criterion of §5.4.7, p. 97, the
component sheaves of §5.5, pp. 98–99, and the finiteness criterion
in §§4.10.2–5, pp. 71–73.

Let \(D\) be the generically regular base of the original parameter
on a smooth family \(X_0\to B_0\). Take groups \(J_0,J'_0\) on
the coefficient space. Assume on each geometric curve over \(D\)
that anisotropy, defined by finiteness of the components for \(J_0\),
is equivalent to finiteness of the components for \(J'_0\).

Make an integral surjective change of ground scheme
\(\operatorname{Spec} k\to B_0\) with \(k\) algebraically closed,
pulling back the curve, parameter scheme and coefficients. Use the
induced section `changedParameter` and the inverse image of the
regular coefficient open. Assume the changed curve is smooth of
relative dimension one and separated, the changed parameter scheme
locally of finite type over \(k\), and the toral map surjective and
étale over the regular coefficient open. Use a smooth affine
commutative group \(J\) on the new coefficients and its smooth
relative identity component \(J'\), identified with the pullback
of \(J'_0\). Only the neutral model needs this identification.

For every rational mark take a frontier stratification of the pointed
space, labelled monotonically by subgroup pairs \((I,W)\) in a
finite group acting on the finite free cocharacter lattice \(N\).
Assume there is a frame at the mark in the given étale cover of the
curve satisfying `PointedPicardFormulas`. This means that the two
`PicardModel` inputs of `PointedPicardSheaves` exist, including the
charts, rigidified representations and the maps on individual curves
specified by modifications. Those maps are surjective with the dual
images of §4.10.3 for the indicated labels. For the neutral model the
image consists of \(W\)-fixed characters, and for the full model there
is also the condition \(I\subseteq W_0(\kappa)\).

Then \(D\) has a unique open whose geometric points are exactly
the anisotropic ones. The changed generically regular base is
cartesian over \(D\), with integral surjective projection. Pulling
the open back along this projection and then to any pointed space
selects precisely the strata where \(N^W=0\). The restricted
stratification has the induced order and labels.
