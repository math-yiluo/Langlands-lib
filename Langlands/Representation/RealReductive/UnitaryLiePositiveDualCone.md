# Positive dual functionals and compact trace sublevels

The set `unitaryLiePositiveDualCone` consists of the real continuous linear
functionals \(\ell\) satisfying \(\ell(X)\ge\varepsilon\|X\|\) throughout
`unitaryLiePositiveCone` for some \(\varepsilon>0\). The intersection of the
positive cone with the ambient unit sphere is compact. Joint continuity of
evaluation and the tube lemma give a neighborhood of each such \(\ell\) with
one positive lower bound on that entire intersection. Scaling a nonzero cone
point to unit norm extends the bound to the full cone. This proves openness
and provides locally uniform bounds.

The inequality puts each closed cone sublevel \(\ell(X)\le R\) inside a
closed ball of radius \(R/\varepsilon\), so the sublevel is compact. In
particular, the continuous linear functional `unitaryLieConeTrace` belongs to
the positive dual cone. It sums the real traces of the Hermitian coordinates.
All the traces are nonnegative on the positive cone. A positive semidefinite
matrix of trace zero is zero, and each Hermitian coordinate map is invertible
in its factor. Thus the sum is strictly positive on nonzero cone points.
Minimizing this sum on the compact intersection with the unit sphere gives
the required positive bound. If that intersection is empty, the cone has
only the zero point and any positive bound suffices.
