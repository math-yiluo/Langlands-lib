# Infinitesimal form equations and diagonal gradings

This is a matrix calculation for the form models used for the groups of
AGIKMS §§1.1–1.3. The calculations derive a way to construct parabolic pairs
from real diagonal weights in the real reductive group formalism.

For a form with Gram unit \(J\) and real linear anti-involution \(s\),
`IsometryModel.lie_iff` identifies the Lie algebra of its isometries with
the solutions of \(s(X)J+JX=0\). For the forward direction the curve
\(\exp(t s(X)) J \exp(t X)\) is constant by the isometry equation.
Comparing the product derivative at zero with the derivative of the
constant curve gives the result. Conversely \(J(tX)=(-t s(X))J\), so
the exponential intertwining identity makes the same curve constant.
The open subgroup inclusion gives `realize_lie` with the same Lie algebra.

`ClassicalForm.FormLie` records an entry test when \(J\) has its only
nonzero entry in column \(i\) at row \(p(i)\), with value \(c_i\), where
\(p\) is involutive and \(s\) is transpose followed by the scalar
automorphism \(\sigma\). In `FormLie.ofModel` the two matrix products
at row \(p(i)\), column \(j\) reduce to one summand each. Since \(p\)
is onto, all entries vanish exactly when
\[
  \sigma(X_{p(j),p(i)})c_j+c_i X_{ij}=0
\]
for every \(i,j\).

For real weights satisfying \(d_{p(i)}=-d_i\), `FormLie.grading` takes
the diagonal matrix with entries \(d_i\) mapped to the coefficient field.
The two terms vanish separately off the diagonal and cancel on it because
\(\sigma\) fixes real scalars. Conjugate transpose fixes this diagonal,
which gives the self-adjointness required by `SmoothModel.Grading`.
