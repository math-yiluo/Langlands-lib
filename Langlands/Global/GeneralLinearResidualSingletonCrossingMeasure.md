# Euclidean residue measure at a singleton crossing

Write \(m_i>0\) for the interval lengths and \(d_i\) for the block ranks.
The Euclidean centre space expands the imaginary centre translation
\(y_i\) into \(m_i\) identical block translations, with
\(\sum_i m_i d_i y_i=0\). For distinct intervals \(t,h\) of equal rank,
`intervalCentreDifferenceNormal` represents the functional
\(D(y)=y_t-y_h\) in the induced inner product. Its centre coordinates
are \(1/m_t\) at \(t\), \(-1/m_h\) at \(h\) and zero elsewhere.
The central equation holds because the two rank contributions cancel.
The squared norm of the normal \(n\) is \(1/m_t+1/m_h\).

Let \(u\) be a unit slicing direction with \(c=D(u)>0\).
`singletonCrossingProjection` sends \(w\) to \(w-D(w)u/c\) in
\(\ker D\), represented by the orthogonal complement of \(n/\|n\|\).
`measurePreserving_singletonCrossingProjection` gives

\[
P_*\big(c^{-1}\operatorname{vol}_{u^\perp}\big)
  =\|n\|^{-1}\operatorname{vol}_{\ker D}.
\]

The proof applies `measurePreserving_orthogonalProjectionAlong` to the
unit normal and multiplies both measures by \(1/\|n\|\).
The normalized slope is \(c/\|n\|\), so the source density is \(1/c\).
The theorem `inv_norm_intervalCentreDifferenceNormal` gives this
remaining density as \(\sqrt{m_t m_h/(m_t+m_h)}\).

At the pole of `singletonLinePole`, the imaginary line coordinate is
\(-D(w)/c\). Thus the imaginary translation at the pole is \(P(w)\).
The theorem `singletonCrossingProjection_mem_ball_iff` identifies
the strict height inequalities in the residue sum, together with the
closed base-ball condition, with the open ball in the crossing plane.
The proof uses \(\|P(w)\|^2=\|w\|^2+|D(w)/c|^2\).
For a strongly measurable complex integrand on the crossing plane,
`setIntegral_singletonCrossingProjection` restricts the measure
identity to that open ball and applies the integral pushforward formula.

The calculation applies to the simple pole of the singleton shift in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, formula (3).
In the measure convention of §II.2, the relative density on passing
from two equal-rank intervals to their join is the same factor
\(\sqrt{m_t m_h/(m_t+m_h)}\). The adjacent differences within an
interval of length \(m\) have Gram determinant \(m\). The central form
is perpendicular to those differences and has the same norm before
and after a join. The ratio of the two reciprocal Jacobians then
gives the stated factor. [Original article](https://www.numdam.org/articles/10.24033/asens.1595/)
