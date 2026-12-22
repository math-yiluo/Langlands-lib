# Orbital measures and the elliptic vector on the identity part

`UnipotentMeasureCoordinatesStatement` gives a criterion for projection to
the unipotent range in terms of orbital integrals. It is a consequence of
the basis formalism and the measure comparison in Arthur, *A stable trace
formula. I. General expansions*, (1.4), pp. 18–19, used in the coefficient
expansion (2.6)–(2.8), pp. 29–33.

Fix the part $p$ containing an identity class. Let $P$ be a finite family
of rational orbital measures as in `UnipotentLifts`, with labels $b$, raw
coefficients $a_b$, orbital integrals $O_b$, basis labels $e_b$ in the
unipotent range and ratios $q_b$. Write $A_p$ for the invariant basis of
the specified subspace $U_p$ of the test dual.

For any $d\in U_p$, the equality
$$
d(f)=\sum_b a_b O_b(f)
$$
for every test $f$ is equivalent to the coordinate identities
$$
(A_p^{-1}d)_j=\sum_{b\,\colon\, e_b=(p,j)}a_b q_b
$$
for every $j$. Here $A_p^{-1}$ denotes the coordinate map of the basis.
The statement uses `coord` to write the filtered sum. It allows repeated
labels and includes the coordinates of nonorbital basis vectors.

In particular, the distributional equality for `C.ellipticVector p` is
equivalent to `P.ProjectsAt C a γ` for every unipotent index $\gamma$.
This characterizes that equality without asserting a formula for the
raw coefficients.
