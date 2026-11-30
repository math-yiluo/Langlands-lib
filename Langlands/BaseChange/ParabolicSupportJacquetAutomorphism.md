# Entrywise covariance on a parabolic Jacquet support grade

The geometric lemma of Bernstein and Zelevinsky (1977), Geometrical Lemma
2.12 (printed p. 448) with Theorem 5.2 (printed p. 460), identifies a
Jacquet support grade with induction from a refined Levi. For an
entrywise automorphism of finite order, the comparison here carries the
pointwise covariance of two upper support sections to pointwise
covariance of their images in the normalized refined induction. The
coefficient map on those images is the map on refined Jacquet modules
induced by the original intertwiner.

The proof uses `parabolicJacquetSupportOrbitIso_on_support` to express both
images in the normalized orbit coinvariants as classes of orbit
restrictions. Restriction evaluates the original section at the inverse
of the representative times a target parabolic element. The entrywise
automorphism fixes the permutation matrix and commutes with
multiplication and inversion, so the two restrictions satisfy the
covariance hypothesis of `parabolicOrbitJacquetComparison_periodic`.
Composing the two comparisons gives the claimed formula on the actual
support grade.
