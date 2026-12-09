# Positive semidefinite support of a chamber collision value

The map `unitaryLieHermitianCoordinate` sends a matrix \(X_i\) to
\(H_i=-\mathrm{i}J_{p_i}X_i\). It sends conjugation by \(g_i^{-1}\) to
congruence \(H_i\mapsto g_i^*H_i g_i\) because
\(g_i^{-1}=J_{p_i}g_i^*J_{p_i}\). The set `unitaryLiePositiveCone` consists
of tuples for which all \(H_i\) are positive semidefinite. The proof of
closedness uses the Hermitian equations and the nonnegativity of each
continuous quadratic form \(v^*H_i v\).

On the diagonal angle map, \(H_i\) has entries \(\theta_{i,a}\) on the
positive signature indices and \(-\theta_{i,a}\) on the negative indices.
When all these entries are strictly positive, congruence puts every orbit
point in `unitaryLiePositiveCone`. Such angles form an open set and one
can choose distinct coordinates of the requisite signs in every factor,
so this set meets an ordered chamber.

For any ordered chamber meeting that open set, the chamber collision value
vanishes on each smooth compactly supported test that vanishes on the
positive semidefinite cone. The weighted orbital integral is zero on the
open set of angles just described, so all of its derivatives vanish there.
A positive ray through an angle in the intersection stays in the
intersection and tends to zero. The chamber limit along that ray is
therefore zero.
