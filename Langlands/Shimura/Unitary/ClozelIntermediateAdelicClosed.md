# Closedness of Clozel's intermediate adelic subgroup

Write \(G\) for the rational similitude group of the central simple unitary datum, \(U\) for its multiplier-one subgroup, and \(S\) for the scalar torus. The canonical multiplier \(\nu:G(\mathbb A)\to \mathbb A_{\mathbb Q}^\times\) is a continuous homomorphism in the adelic point topologies. The subgroup

\[
J=S(\mathbb A)G(\mathbb Q)U(\mathbb A)
\]

is the inverse image under \(\nu\) of \(\nu(G(\mathbb Q))\mathbb A_{\mathbb Q}^{\times2}\). Indeed, the adelic kernel of the multiplier is the image of the unitary adelic points and its restriction to scalar adeles is squaring. Conversely, if the multiplier of an adelic point is the product of a rational multiplier and an idele square, divide by the corresponding principal point and scalar point. The remaining point has multiplier one.

Rational scalar points have multipliers equal to all principal idele squares. Hence \(\nu(G(\mathbb Q))\) lies between the principal squares and the principal ideles. Applying `NormOneIdeleClass.isClosed_sup_squares` and pulling back the resulting closed set proves that \(J\) is closed.

This proves the closedness assertion of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Lemma 5.7, printed p. 137, for the represented groups of the central simple unitary datum.
